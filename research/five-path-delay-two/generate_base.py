from functools import cache
from pathlib import Path

output = Path(__file__).resolve().parent
widths = [2 * (i // 2) + 1 for i in range(10)]


@cache
def width(mask):
    return sum(w for i, w in enumerate(widths) if (mask >> i) & 1)


@cache
def pack(mask, demands):
    if len(demands) == 1:
        return (mask,) if width(mask) >= demands[0] else None
    low = demands[0]
    high = low + width(mask) - sum(demands)
    subset = mask
    while subset:
        if low <= width(subset) <= high:
            tail = pack(mask ^ subset, demands[1:])
            if tail is not None:
                return (subset, *tail)
        subset = (subset - 1) & mask
    return None


total = 0
for a in range(1, 10):
    declarations = [
        'import FiveBaseCheck',
        '',
        'namespace FiveSlotPacking',
        '',
        'set_option maxRecDepth 16000',
        'set_option maxHeartbeats 0',
        '',
    ]
    for b in range(a, (45 - a) // 4 + 1):
        words = 0
        for c in range(b, (45 - a - b) // 3 + 1):
            for d in range(c, (45 - a - b - c) // 2 + 1):
                demand = (a, b, c, d, 45 - a - b - c - d)
                slots = pack((1 << 10) - 1, demand)
                assert slots is not None, demand
                code = sum(bin_id << (3 * i) for bin_id, mask in enumerate(slots)
                           for i in range(10) if (mask >> i) & 1)
                words |= code << (30 * (c * 23 + d))
                total += 1
        declarations.extend([
            f'theorem base_{a}_{b} : ∃ words, VerifyRow {a} {b} words := by',
            f'  refine ⟨0x{words:x}, ?_⟩',
            '  decide +kernel',
            '',
        ])
    declarations.append('end FiveSlotPacking')
    (output / f'FiveBaseRows{a}.lean').write_text('\n'.join(declarations) + '\n')

assert total == 1747
print(f'Packed {total} sorted positive profiles of total 45.')
