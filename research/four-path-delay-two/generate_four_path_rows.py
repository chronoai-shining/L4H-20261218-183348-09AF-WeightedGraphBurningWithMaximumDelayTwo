from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
widths = [2 * (j // 2) + 1 for j in range(8)]
slack_rows = [xs for xs in product(range(3), repeat=4) if sum(xs) == 2]
assignments = {}
for slots in product(range(4), repeat=8):
    totals = [0] * 4
    for i, bin_index in enumerate(slots):
        totals[bin_index] += widths[i]
    if min(totals) == 0:
        continue
    code = sum(b << (2 * i) for i, b in enumerate(slots))
    for slack in slack_rows:
        demand = tuple(s - t for s, t in zip(totals, slack))
        if min(demand) > 0:
            assignments.setdefault(demand, code)

rows = []
for a in range(1, 28):
    words = 0
    for b in range(1, 29-a):
        for c in range(1, 30-a-b):
            demand = (a, b, c, 30-a-b-c)
            witness = assignments[demand]
            words |= witness << (16 * (b * 31 + c))
    rows.append(words)

assert len(assignments) == 3654
chunk_size = 4
for start in range(0, len(rows), chunk_size):
    module = start // chunk_size
    declarations = ['import FourPathBaseCheck', '', 'namespace FourPathPacking', '',
                    'set_option maxRecDepth 16000', 'set_option maxHeartbeats 0', '']
    for a in range(start + 1, min(start + chunk_size, len(rows)) + 1):
        declarations.append(f'theorem baseRow{a} : ∃ words, VerifyRow {a} words := by\n'
                            f'  refine ⟨0x{rows[a-1]:x}, ?_⟩\n  decide +kernel\n')
    declarations.append('end FourPathPacking')
    (out / f'BaseRows{module}.lean').write_text('\n'.join(declarations) + '\n')

print(f'Constructed {len(assignments)} ordered demand certificates in 27 rows')
