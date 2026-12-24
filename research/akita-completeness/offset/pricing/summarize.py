"""Summarize w2_probe planner logs: one compact line per level per variant."""
import re, sys, pathlib
def short(line):
    f = dict(kv.split('=',1) for kv in line.split('\t')[1:] if '=' in kv)
    name = line.split('\t')[0]
    keys = ['d_a','blocks','positions','inner','fold','interval','A_rank','A_route','B_rank','D_rank','payload','in','out','l2_cap']
    out = [name] + [f"{k}={f[k]}" for k in keys if k in f]
    if name == 'T':
        m = re.search(r'z_coords: (\d+).*?e_field_elems: (\d+), t_field_elems: (\d+), z_linf_cap: (\w+(?:\(\d+\))?), z_rice_low_bits: (\d+), z_payload_bytes: (\d+)', f.get('shape',''))
        if m: out.append("z_coords=%s e=%s t=%s z_linf=%s rice=%s z_budget=%s" % m.groups())
    return ' '.join(out)
for path in sys.argv[1:]:
    text = pathlib.Path(path).read_text()
    print('###', pathlib.Path(path).stem)
    for line in text.splitlines():
        if re.match(r'^(L\d|T)\t', line): print('  ', short(line))
        elif line.startswith(('planner_estimate_bytes','proof_estimate_bytes','proof_bound_bytes','min_security_bits','planner_seconds')): print('  ', line.replace('\t',' '))
        elif line.startswith('sis\t') and ('fold 3' in line or 'fold 4' in line or 'terminal' in line or 'fold 2' in line): print('  ', line.replace('\t',' '))
