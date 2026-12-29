from root64 import base, binary, eta, fee, prefix

one = 4 * fee(63, 241, 4) + fee(127, 784, 2)
assert 784 - 240 > 543
assert (
    eta ** (96 * 128) * (base + 3 * prefix)
    + eta**512 * (binary + 2 * fee(127, 380, 4))
    + eta**256 * one
) * 2**155 < 1
