#!/usr/bin/env python3
"""Validate the YAML against the pinned v0.4 schema and this package's exports."""
import json

import jsonschema
import yaml

from check_release import ROOT, check


class UniqueKeysLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        self.flatten_mapping(node)
        result = {}
        for key_node, value_node in node.value:
            key = self.construct_object(key_node, deep=deep)
            if key in result:
                raise ValueError(f'Duplicate YAML key: {key}')
            result[key] = self.construct_object(value_node, deep=deep)
        return result


def main():
    check()
    text = (ROOT / 'formalization.yaml').read_text()
    if len(text.encode()) > 1024 * 1024:
        raise ValueError('Metadata exceeds one MiB')
    data = yaml.load(text, Loader=UniqueKeysLoader)
    schema = json.loads((ROOT / 'verification/formalization-v0.4.schema.json').read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(data)
    lock = json.loads((ROOT / 'verification/source-lock.json').read_text())
    results = data['status']['main_results']
    if len(results) != 9 or {x['declaration'] for x in results} != set(lock['comparison_theorems']):
        raise ValueError('Metadata must describe precisely the nine proved exports')
    for item in results:
        if item['file'] != lock['public_theorem_files'][item['declaration']]:
            raise ValueError('Metadata theorem/file mapping mismatch')
        if item.get('comparator_config') != 'comparator.json' or item['sorry_count'] != 0:
            raise ValueError('Metadata proof or comparator status mismatch')
        if set(item['axioms']) != {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError('Metadata axiom mismatch')
    if data['status']['sorry_count'] != 0 or data['status']['sorry_in_definitions'] != 0:
        raise ValueError('Proof-development placeholder counts must exclude Challenge holes')
    if data['project']['license'] != 'Apache-2.0':
        raise ValueError('Metadata license mismatch')
    if not data['project'].get('responsible_maintainers'):
        raise ValueError('Palomar requires a responsible maintainer')
    if any(source['type'] != 'paper' for source in data['sources']):
        raise ValueError('This submission describes a source paper')
    print('METADATA PASS: duplicate keys, pinned v0.4 schema, nine exports and package conventions.')


if __name__ == '__main__':
    main()
