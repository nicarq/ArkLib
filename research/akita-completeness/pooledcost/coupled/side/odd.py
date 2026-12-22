from lowprofile import THRESHOLDS
import json


def odd_steps():
    targets = THRESHOLDS
    f = [
        [
            [max(0, ((i + j + 8) % 16 - 8) ** 2 - t) for j in range(16)]
            for i in range(16)
        ]
        for t in targets
    ]
    top = [[0] * 32 for t in targets]

    def visit(a, h, p):
        for row, table in zip(top, f):
            row[h] = max(row[h], max(sum(x * y for x, y in zip(d, p)) for d in table))
        if h < 31:
            for b in range(a, 8, 2):
                v = [p[(i - b) % 16] + p[(i + b) % 16] for i in range(16)]
                visit(b, h + 1, v)

    visit(1, 0, [1] + [0] * 15)
    return top


if __name__ == "__main__":
    with open("odd.json", "w") as f:
        json.dump(odd_steps(), f)
