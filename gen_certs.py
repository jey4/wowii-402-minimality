#!/usr/bin/env python3
"""Solve every exported formula with CaDiCaL and trim the LRAT proofs.

Untrusted: the Lean kernel re-checks every certificate."""
import glob, os, shutil, subprocess, sys, time

CADICAL = shutil.which('cadical') or os.path.join(
    subprocess.check_output(['lean', '--print-prefix'], text=True).strip(), 'bin', 'cadical')

os.makedirs('certs', exist_ok=True)
failed = []
for cnf in sorted(glob.glob('cnf/*.cnf')):
    name = os.path.basename(cnf)[:-4]
    raw = f'cnf/{name}.lrat'
    t0 = time.time()
    r = subprocess.run([CADICAL, '-q', '-n', '--lrat', '--no-binary', cnf, raw],
                       capture_output=True, timeout=900)
    if r.returncode != 20:
        failed.append((name, r.returncode))
        continue
    steps, empty = {}, None
    with open(raw) as f:
        for line in f:
            tok = line.split()
            if tok[1] == 'd':
                continue
            nums = list(map(int, tok))
            cid, z = nums[0], nums.index(0, 1)
            lits, hints = nums[1:z], nums[z + 1:-1]
            assert all(h > 0 for h in hints), 'RAT step'
            steps[cid] = (lits, hints)
            if not lits:
                empty = cid
    need, stack = set(), [empty]
    while stack:
        c = stack.pop()
        if c in need or c not in steps:
            continue
        need.add(c)
        stack.extend(steps[c][1])
    # original clauses of the formula, by their 1-based position
    with open(cnf) as f:
        next(f)
        orig = {i: list(map(int, line.split()[:-1])) for i, line in enumerate(f, 1)}
    rows = {c: steps[c] for c in need}
    for c in need:
        for h in steps[c][1]:
            if h not in steps:
                rows[h] = (orig[h], [])
    # rename variables densely, in order of first appearance
    dense = {}
    for c in sorted(rows):
        for l in rows[c][0]:
            dense.setdefault(abs(l), len(dense))
    with open(f'certs/{name}.txt', 'w') as out:
        for c in sorted(rows):
            lits, hints = rows[c]
            enc = [2 * dense[abs(l)] + (l < 0) for l in lits]
            out.write(f"{c};{' '.join(map(str, map(int, enc)))};{' '.join(map(str, hints))}\n")
        for v, d in sorted(dense.items(), key=lambda kv: kv[1]):
            out.write(f'v {d} {v}\n')
    print(f'{name}: {len(need)} steps, {os.path.getsize(f"certs/{name}.txt")/1e3:.0f} kB, '
          f'{time.time()-t0:.2f}s')
    os.remove(raw)
if failed:
    sys.exit(f'not UNSAT: {failed}')
