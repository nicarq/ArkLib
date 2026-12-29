import random
from pathlib import Path


def example(count):
    rng = random.Random(200000 + count)
    level = (47009140 / (7 * count * 224)) ** 0.5
    prob = (level**2 - int(level) ** 2) / (2 * int(level) + 1)

    def digit():
        return rng.choice((-1, 1)) * (int(level) + (rng.random() < prob))

    raw = []
    for _ in range(7):
        for _ in range(count):
            raw.extend(digit() for _ in range(32))
            for _ in range(48):
                a, b = digit(), digit()
                raw.extend((a + b, b - a))
        raw.extend([0] * (128 * (128 - count)))
    print(count, level, sum(x * x for x in raw))
    Path(f"num{count}.i8").write_bytes(bytes(x % 256 for x in raw))


for n in (128, 84, 80, 76, 72, 68, 64, 56):
    example(n)
