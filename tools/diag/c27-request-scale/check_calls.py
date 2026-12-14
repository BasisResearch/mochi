#!/usr/bin/env python3
"""Check the shipping client and independent native oracle use distinct paths."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('workspace', type=Path)
    args = ap.parse_args()
    ws = args.workspace.resolve()
    main_c = (ws / 'spec/.lake/build/ir/Main.c').read_text()
    dense_c = (ws / 'spec/.lake/build/ir/Mochi/Impl/Fast/Sha256Dense.c').read_text()
    oracle_c = (ws / 'tools/diag/c27-request-scale/.lake/build/ir/CloneScaleCheck.c').read_text()
    checks = {
        'shipping_calls_dense_apply': bool(re.search(r'=\s*lp_mochi_Mochi_Remote_PullDense_apply\(', main_c)),
        'shipping_does_not_call_old_apply': not bool(re.search(r'=\s*lp_mochi_Mochi_Remote_PullHash_apply\(', main_c)),
        'dense_word_reader_uses_array_ofFn': 'l_Array_ofFn___redArg' in dense_c,
        'dense_has_no_reference_list_ofFn': 'Hash_Sha256_Vec_ofFn' not in dense_c,
        'oracle_calls_old_validator': bool(re.search(r'=\s*lp_mochi_Mochi_Remote_PullHash_checkLoad\(', oracle_c)),
        'oracle_calls_new_apply': bool(re.search(r'=\s*lp_mochi_Mochi_Remote_PullDense_apply\(', oracle_c)),
        'oracle_keeps_original_hash': bool(re.search(r'=\s*lp_mochi_Mochi_Impl_Fast_Sha256R_sha256\(', oracle_c)),
    }
    symbols = subprocess.check_output(['nm', '-an', str(ws / 'spec/.lake/build/bin/mochi')], text=True)
    checks['dense_apply_in_native_client'] = 'lp_mochi_Mochi_Remote_PullDense_apply' in symbols
    print(json.dumps(checks, indent=2))
    assert all(checks.values()), 'compiled call routing or independent oracle missing'


if __name__ == '__main__':
    main()
