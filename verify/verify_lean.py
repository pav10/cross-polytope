#!/usr/bin/env python3
"""Gate for the Lean formalisation (docs/LEAN.md).

1. The sources under lean/CrossPolytope contain no `sorry`, `admit`, `axiom` declaration or `native_decide`.
2. `lake build` succeeds (the library and the `massrun`, `boxrun15` executables).
3. `#print axioms` of the main theorems lists only Lean's standard axioms
   (propext, Classical.choice, Quot.sound).

Prints `LEAN PASS` on success. Not part of run_all.py: it needs the Lean toolchain and Mathlib (docs/LEAN.md).
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
LAKE = os.environ.get('LAKE', os.path.expanduser('~/.elan/bin/lake'))
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
THEOREMS = [
    'CrossPolytope.passes_of_frame',
    'CrossPolytope.inv_initBox',
    'CrossPolytope.reduce17',
    'CrossPolytope.s17_data',
    'CrossPolytope.prop_D2_s17',
    'CrossPolytope.s15_data',
    'CrossPolytope.frame15',
    'CrossPolytope.realise15',
    'CrossPolytope.reduce15',
    'CrossPolytope.s15_det',
    'CrossPolytope.prop_D1_s15',
    'CrossPolytope.words_ok9',
    'CrossPolytope.words_ok10',
    'CrossPolytope.word_sound',
    'CrossPolytope.reduce910',
    'CrossPolytope.d910_9',
    'CrossPolytope.d910_10',
    'CrossPolytope.prop_D2_s910',
    'CrossPolytope.theorem_Z_of_steps',
    'CrossPolytope.Dpack_bounds',
    'CrossPolytope.two_thirds_le_det',
    'CrossPolytope.det_Bζ',
    'CrossPolytope.zeta_admissible',
    'CrossPolytope.cert_zbox',
    'CrossPolytope.Dstar_lt_Dplus',
    'CrossPolytope.frame_one_le',
    'CrossPolytope.frame_minVec',
    'CrossPolytope.index_le_24',
    'CrossPolytope.maxFrame_coord',
    'CrossPolytope.maxFrame_det_le',
    'CrossPolytope.ncard_minVecs_le',
    'CrossPolytope.facet',
    'CrossPolytope.gap',
    'CrossPolytope.perfection',
    'CrossPolytope.minVecs_span',
    'CrossPolytope.perfection_rank',
    'CrossPolytope.minimiser_frame',
    'CrossPolytope.caratheodory',
    'CrossPolytope.farkas',
    'CrossPolytope.trace_nonneg',
    'CrossPolytope.eutaxy',
    'CrossPolytope.eutaxy_sum',
    'CrossPolytope.strata_cert',
    'CrossPolytope.stratumLat_eq',
    'CrossPolytope.exclusions',
    'CrossPolytope.exists_hnf',
    'CrossPolytope.quadB_ok',
    'CrossPolytope.checkH_sound',
    'CrossPolytope.strata',
    'CrossPolytope.B_sign',
    'CrossPolytope.planar_minkowski',
    'CrossPolytope.witOK_all',
    'CrossPolytope.blocks_four',
    'CrossPolytope.blocks_three',
    'CrossPolytope.prop_B_forced',
    'CrossPolytope.c6_core',
    'CrossPolytope.prop_C6',
    'CrossPolytope.slice_cert',
    'CrossPolytope.volume_slice',
    'CrossPolytope.exists_lat_mem',
    'CrossPolytope.B_layer',
    'CrossPolytope.layerOK_all',
    'CrossPolytope.prop_B_layers',
    'CrossPolytope.gridOK_true',
    'CrossPolytope.window',
    'CrossPolytope.axis_core',
    'CrossPolytope.window_case',
    'CrossPolytope.prop_C7_25',
    'CrossPolytope.block_det',
    'CrossPolytope.det_ge_eight',
    'CrossPolytope.core30',
    'CrossPolytope.pre30_det',
    'CrossPolytope.prop_C30',
    'CrossPolytope.parity',
    'BoxSearch.polyR_mem',
    'BoxSearch.MA_det',
    'BoxSearch.leaf_sound',
    'BoxSearch.chk_sound',
    'BoxSearch.run_sound',
    'BoxSearch.realise',
    'BoxSearch.case_det',
    'BoxSearch.reduce8',
    'BoxSearch.all_solved',
    'CrossPolytope.pre8_of_frame',
    'CrossPolytope.pre8_det',
    'CrossPolytope.prop_D1_s8',
    'MassBox.tightenAll_sound',
    'MassBox.sigma_id',
    'MassBox.exists_sigma',
    'MassBox.ruleStep_sound',
    'MassBox.propagate_sound',
    'MassBox.detIv_sound',
    'MassBox.finalB_sound',
    'MassBox.visit_sound',
    'MassBox.search_sound',
    'MassBox.mkCut_ok',
    'MassBox.propagateA_sound',
    'MassBox.visitA_sound',
    'MassBox.affine14_sound',
    'CrossPolytope.s14_data',
    'CrossPolytope.words_ok14',
    'CrossPolytope.search14_sound',
    'CrossPolytope.hand2',
    'CrossPolytope.not_extreme',
    'CrossPolytope.odd_close',
    'CrossPolytope.close2',
    'CrossPolytope.s14_main',
    'CrossPolytope.prop_D2_s14',
    'CrossPolytope.IndexOne.noExt_seven',
    'CrossPolytope.IndexOne.config_card',
    'CrossPolytope.IndexOne.N_le_ten',
    'CrossPolytope.IndexOne.ten_le_N',
    'CrossPolytope.IndexOne.trace_sq_nonpos',
    'CrossPolytope.IndexOne.mem_E_of_trace',
    'CrossPolytope.IndexOne.exists_K',
    'CrossPolytope.ZetaRigid.zeta_rigid',
    'CrossPolytope.IndexOne.eleven_le_N',
    'CrossPolytope.index_one',
]
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide)\b|^\s*(private\s+)?axiom\s', re.M)


def strip_comments(src):
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    return re.sub(r'--[^\n]*', '', src)


def main():
    srcdir = os.path.join(ROOT, 'CrossPolytope')
    files = sorted(os.path.relpath(os.path.join(d, n), srcdir) for d, _, ns in os.walk(srcdir) for n in ns)
    for name in files:
        if name.endswith('.lean'):
            with open(os.path.join(srcdir, name), encoding='utf-8') as f:
                m = FORBIDDEN.search(strip_comments(f.read()))
            if m:
                sys.exit(f'LEAN FAIL: {name} contains {m.group(0).strip()!r}')
    r = subprocess.run([LAKE, 'build', 'CrossPolytope', 'massrun', 'boxrun15'], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit('LEAN FAIL: lake build\n' + r.stdout[-3000:] + r.stderr[-3000:])
    if 'sorry' in r.stdout + r.stderr:
        sys.exit('LEAN FAIL: build output mentions sorry')
    with tempfile.NamedTemporaryFile('w', suffix='.lean', dir=ROOT, delete=False) as f:
        f.write('import CrossPolytope\n' + ''.join(f'#print axioms {t}\n' for t in THEOREMS))
        tmp = f.name
    try:
        r = subprocess.run([LAKE, 'env', 'lean', tmp], cwd=ROOT, capture_output=True, text=True)
    finally:
        os.unlink(tmp)
    out = r.stdout + r.stderr
    if r.returncode != 0:
        sys.exit('LEAN FAIL: #print axioms\n' + out[-3000:])
    blocks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    seen = {b[0] for b in blocks}
    missing = [t for t in THEOREMS if t not in seen]
    if missing:
        sys.exit(f'LEAN FAIL: no axiom report for {missing}\n{out[-3000:]}')
    for name, axs in blocks:
        extra = {a.strip() for a in axs.replace('\n', ' ').split(',') if a.strip()} - STANDARD
        if extra:
            sys.exit(f'LEAN FAIL: {name} uses {sorted(extra)}')
    print(f'LEAN PASS {len(THEOREMS)} theorems, standard axioms only')


if __name__ == '__main__':
    main()
