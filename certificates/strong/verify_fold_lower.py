"""Exact rational post-fold sensitivity bound for the strong-damping proof."""

from fractions import Fraction as Q
from math import factorial, isqrt
import argparse
import json
from pathlib import Path


def exp_partial(x, order):
    return sum((x ** i / factorial(i) for i in range(order + 1)), Q(0))


def sqrt_bracket(x, scale):
    if x < 0:
        raise ValueError("Negative square-root input")
    radicand = x * scale ** 2
    b = isqrt(radicand.numerator // radicand.denominator)
    return Q(b, scale), Q(b + 1, scale)


def fold_grid(cells=128, delta_max=Q(1, 8), right=Q(4), scale=2 ** 24):
    p0_floor = Q(37, 50)
    p0_ceiling = Q(3, 2)
    z = p0_floor / 2
    h = right / cells
    data = []
    for i in range(cells):
        left = i * h
        end = left + h
        xmin = 1 - delta_max * end
        if xmin <= 0:
            raise ValueError("The post-fold grid must lie in the positive half-plane")
        sqrt_lower, _ = sqrt_bracket(p0_floor ** 2 + 2 * left - delta_max * left ** 2, scale)
        _, sqrt_upper = sqrt_bracket(p0_ceiling ** 2 + 2 * end, scale)
        p_low = max(sqrt_lower, p0_floor + left ** 2 - delta_max * left ** 3 / 3)
        p_high = end ** 2 + sqrt_upper
        assert 0 <= z < p_low <= p_high
        at_left = min((p_low - z) / p_low ** 2, (p_high - z) / p_high ** 2)
        slope = xmin * at_left / (1 + xmin * h / p_low ** 2)
        assert slope > 0
        linear_end = z + h * slope
        # Direct check of the barrier inequality at the largest comparison value.
        left_rhs = xmin * (p_low - linear_end) / p_low ** 2
        right_rhs = xmin * (p_high - linear_end) / p_high ** 2
        assert slope <= min(left_rhs, right_rhs)
        rounded = linear_end * scale
        z_next = Q(rounded.numerator // rounded.denominator, scale)
        data.append((left, end, p_low, p_high, z, slope, z_next))
        z = z_next
    return z, data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data", type=Path)
    p.add_argument("--at20", action="store_true")
    args = p.parse_args()
    # Strict constants used in the analytic pieces of the proof.
    assert Q(3, 4) - Q(1, 10) / (2 ** 16) > Q(37, 50)
    assert Q(69, 80) ** 2 + Q(5, 8) * Q(69, 32) < Q(9, 4)
    assert Q(270, 199) < Q(7, 5)
    assert exp_partial(Q(17, 20), 3) > Q(369, 160)
    assert Q(7, 5) + Q(17, 30) + Q(41, 160) + Q(3, 4) < 3
    assert exp_partial(Q(13, 4), 8) > 24
    assert Q(33, 4) ** 3 < 24 ** 2 and 24 ** 2 > 8 ** 3
    assert Q(9, 10) * Q(33, 4) > 3 + Q(4, 3) * Q(13, 4)
    if args.at20:
        assert Q(61, 70) ** 2 + Q(5, 8) * Q(61, 28) < Q(9, 4)
        assert exp_partial(Q(3), 8) > 20
        assert Q(147, 20) ** 3 < 20 ** 2 and 20 ** 2 > 7 ** 3
        assert Q(191, 200) * Q(147, 20) > 7
        right, delta = Q(5), Q(1, 7)
        z, data = fold_grid(cells=192, delta_max=delta, right=right)
        assert z > Q(191, 200)
        endpoint = 20
    else:
        right, delta = Q(4), Q(1, 8)
        z, data = fold_grid()
        assert z > Q(9, 10)
        endpoint = 24
    print(f"Exact post-fold lower endpoint Z({right}) >= {z} = {float(z):.12g}")
    print(f"Uniform delta in [0,{delta}], {len(data)} rational cells. All barriers verified.")
    print(f"Strict comparison constants at mu={endpoint} PASS.")
    if args.data:
        args.data.write_text(json.dumps([[str(v) for v in row] for row in data], indent=2)+"\n",
                             encoding="utf-8")


if __name__ == "__main__":
    main()

