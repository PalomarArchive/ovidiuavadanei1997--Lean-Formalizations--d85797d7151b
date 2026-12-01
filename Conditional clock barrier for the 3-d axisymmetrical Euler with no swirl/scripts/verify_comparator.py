#!/usr/bin/env python3
"""Run sandboxed Lake Comparator with the bundled NanoDa and Con-Ron kernels."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

from check_release import check, ROOT
from verify import require_local_directory, checked_environment, write_json, open_output


def main():
    output = ROOT / '.verification'
    require_local_directory(output)
    output.mkdir(exist_ok=True)
    result = {'status': 'RUNNING', 'steps': []}
    result_path = output / 'comparator-result.json'
    write_json(result_path, result)
    try:
        result['source'] = check()
        if sys.platform != 'linux':
            raise RuntimeError('Sandboxed Lake Comparator requires Linux and bubblewrap. '
                               'Run the documented Linux workflow; no sandbox bypass is used.')
        if not shutil.which('bwrap'):
            raise RuntimeError('Install bubblewrap and enable unprivileged user namespaces first.')
        env = checked_environment()
        prefix = Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                      cwd=ROOT, env=env, text=True).strip())
        config = json.loads((ROOT / 'comparator.json').read_text())
        config.pop('enable_nanoda', None)
        kernels = {'nanoda': prefix / 'bin/nanoda_bin', 'con-ron': prefix / 'bin/con-ron'}
        for path in kernels.values():
            if not path.is_file():
                raise RuntimeError(f'Missing bundled checker: {path.name}')
        config['external_kernels'] = {name: [str(path)] for name, path in kernels.items()}
        config['external_kernels']['con-ron'].append('--jobs=2')
        config_path = output / 'comparator-local.json'
        write_json(config_path, config)
        start = time.monotonic()
        with open_output(output / 'comparator.log') as log:
            done = subprocess.run(['lake', 'comparator', '--config', str(config_path)],
                                  cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
        result['steps'].append({'name': 'sandboxed-comparator', 'exit_code': done.returncode,
                                'seconds': round(time.monotonic() - start, 3)})
        if done.returncode:
            raise RuntimeError('Comparator failed; see .verification/comparator.log')
        text = (output / 'comparator.log').read_text()
        for marker in ['nanoda kernel accepts the solution', 'con-ron kernel accepts the solution',
                       'Lean default kernel accepts the solution', 'Your solution is okay!']:
            if marker not in text:
                raise RuntimeError(f'Missing verification result: {marker}')
        result['status'] = 'PASS'
        print('COMPARATOR PASS: statements, literal definitions, axiom closure and three kernels.')
    except BaseException as exc:
        result.update(status='FAIL', error=str(exc))
        raise
    finally:
        write_json(result_path, result)


if __name__ == '__main__':
    main()
