#!/usr/bin/env python3
"""Check the public source snapshot without private tools or Python packages."""
import json
import os
from pathlib import Path
import re
import sys
from urllib.parse import unquote

from lean_source import code, code_hash, sha256

ROOT = Path(__file__).resolve().parents[1]


def has_module_header(text):
    """Skip ordinary nested comments, but never a documentation command."""
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j == -1 else j + 1
        elif text.startswith(('/--', '/-!'), i):
            return False
        elif text.startswith('/-', i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith('/-', i):
                    depth += 1
                    i += 2
                elif text.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                return False
        else:
            return re.match(r'module\b', text[i:]) is not None
    return False


def check_comparison_surface(root, lock):
    """Check the deliberate Challenge holes and prevent definition exemptions."""
    problems = []
    config = json.loads((root / 'comparator.json').read_text())
    expected = lock['comparison_theorems']
    if (config.get('challenge_module'), config.get('solution_module')) != ('Challenge', 'Solution'):
        problems.append('comparison module names')
    if set(config.get('theorem_names', [])) != set(expected) or len(config['theorem_names']) != 9:
        problems.append('comparison theorem inventory')
    # In Lake Comparator, definition_names exempts bodies from comparison.
    # Our literal definitions must instead be checked through theorem type closures.
    if config.get('definition_names', []) != []:
        problems.append('comparison must not exempt definition bodies')
    if set(config.get('permitted_axioms', [])) != {'propext', 'Classical.choice', 'Quot.sound'}:
        problems.append('comparison axiom allowlist')
    if set(config) - {'challenge_module', 'solution_module', 'theorem_names',
                     'definition_names', 'permitted_axioms', 'enable_nanoda'}:
        problems.append('unsupported comparison configuration key')
    text = (root / 'Challenge.lean').read_text()
    body = code(text)
    if len(text.splitlines()) > 1000 or len(text.encode()) > 102400:
        problems.append('Challenge size limit')
    if re.findall(r'^\s*(?:public\s+)?import\s+(\S+)', body, re.M) != ['Mathlib']:
        problems.append('Challenge must import only Mathlib')
    if len(re.findall(r'\bsorry\b', body)) != 9 or len(re.findall(r':= by\s+sorry\b', body)) != 9:
        problems.append('Challenge must have exactly nine deliberate target holes')
    if re.search(r'\b(?:axiom|admit|unsafe|partial|native_decide)\b', body):
        problems.append('forbidden Challenge construct')
    if code((root / 'Solution.lean').read_text()).split() != ['module', 'public', 'import', 'ClockBarrier']:
        problems.append('Solution must only export the proved production library')
    return problems


def check(root=ROOT):
    lock = json.loads((root / 'verification/source-lock.json').read_text())
    problems = []
    expected = lock['files']
    ignored = {'.git', '.lake', '.verification', '__pycache__'}
    paths = []
    for directory, subdirs, names in os.walk(root):
        subdirs[:] = [d for d in subdirs if d not in ignored]
        paths.extend(Path(directory) / name for name in [*subdirs, *names])
    actual = {str(p.relative_to(root)) for p in paths if p.is_file()}
    if actual != set(expected) | {'verification/source-lock.json'}:
        problems.append(f'file inventory: missing={sorted(set(expected)-actual)}, '
                        f'extra={sorted(actual-set(expected)-{"verification/source-lock.json"})}')
    for name, digest in expected.items():
        p = root / name
        if not p.is_file() or sha256(p) != digest:
            problems.append(f'checksum: {name}')
    for p in paths:
        rel = p.relative_to(root)
        if p.is_symlink():
            problems.append(f'symlink: {rel}')
        if p.is_file() and p.suffix == '.lean':
            text = p.read_text()
            if not has_module_header(text):
                problems.append(f'module header: {rel}')
            if len(text.splitlines()) > 10000:
                problems.append(f'Lean file line limit: {rel}')
    problems.extend(check_comparison_surface(root, lock))
    sources = sorted([root / 'ClockBarrier.lean', *root.glob('ClockBarrier/**/*.lean')])
    modules = {str(p.relative_to(root).with_suffix('')).replace('/', '.') for p in sources}
    if modules != set(lock['modules']):
        problems.append('production module inventory')
    forbidden = re.compile(r'\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b|'
                           r'\bset_option\s+(?:maxHeartbeats|maxRecDepth|debug\.)')
    for p in sources:
        name = str(p.relative_to(root))
        text = p.read_text()
        body = code(text)
        if not re.match(r'\s*module\b', body):
            problems.append(f'module header: {name}')
        if forbidden.search(body):
            problems.append(f'forbidden production construct: {name}')
        if code_hash(text) != lock['code_sha256'][name]:
            problems.append(f'code changed: {name}')
        for dep in re.findall(r'^\s*(?:(?:public|private)\s+)?import\s+(\S+)', body, re.M):
            if dep.split('.')[0] not in {'ClockBarrier', 'Mathlib', 'Lean', 'Std', 'Init',
                                         'Batteries', 'Aesop', 'Qq'}:
                problems.append(f'undeclared import: {name}: {dep}')
            if dep.startswith('ClockBarrier') and dep not in modules:
                problems.append(f'missing project import: {name}: {dep}')
    manifest = json.loads((root / 'lake-manifest.json').read_text())
    for package in manifest['packages']:
        if package['type'] != 'git' or not re.fullmatch(r'[0-9a-f]{40}', package['rev']):
            problems.append(f'unpinned dependency: {package["name"]}')
    private = re.compile('/' + r'(?:Users|home)/|/' + r'(?:private/)?tmp/|'
                         r'\.codex/|author-rulings|approval packet|FROZEN_UNPROVED|'
                         r'BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY|'
                         r'gh[pousr]_[A-Za-z0-9]{30,}|AKIA[A-Z0-9]{16}')
    for name in expected:
        p = root / name
        if p.suffix not in {'.lean', '.md', '.json', '.toml', '.cff', '.py', '.yaml', '.yml'}:
            continue
        text = p.read_text()
        # The checker contains patterns, not personal paths or credentials.
        if name != 'scripts/check_release.py' and private.search(text):
            problems.append(f'private reference or credential pattern: {name}')
        if p.suffix == '.md':
            if re.search(r'\\(?:operatorname|DeclareMathOperator|newcommand|def)\b', text):
                problems.append(f'unsupported Markdown math macro: {name}')
            for target in re.findall(r'\]\(([^\s)]+)\)', text):
                if re.match(r'[a-z]+://|#|mailto:', target):
                    continue
                q = (p.parent / unquote(target.split('#')[0])).resolve()
                if not q.is_relative_to(root.resolve()) or not q.exists():
                    problems.append(f'broken or external local link: {name}: {target}')
    if problems:
        raise ValueError('\n'.join(problems))
    return {'status': 'PASS', 'files': len(expected) + 1, 'production_modules': len(modules),
            'source_snapshot': sha256(root / 'verification/source-lock.json')}


if __name__ == '__main__':
    try:
        print(json.dumps(check(), indent=2))
    except (ValueError, KeyError, OSError) as exc:
        print(f'RELEASE CHECK FAILED: {exc}', file=sys.stderr)
        sys.exit(1)
