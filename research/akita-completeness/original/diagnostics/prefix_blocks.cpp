#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

namespace {
using Group = std::array<std::uint8_t, 930>;

bool forty_bases(const Group &block, int shift) {
    std::array<int, 372> pairs;
    for (int i = 0; i < 372; ++i) {
        int k = 5 * (i % 186);
        int a = shift + 2 * (i / 186);
        pairs[i] = block[k + a % 5] ^ block[k + (a + 1) % 5];
    }
    for (int round = 0; round < 40; ++round) {
        int basis[8]{}, rank = 0;
        for (int &column : pairs) {
            int v = column;
            while (v) {
                int p = std::countr_zero(static_cast<unsigned>(v));
                if (!basis[p]) {
                    basis[p] = v;
                    column = 0;
                    ++rank;
                    break;
                }
                v ^= basis[p];
            }
            if (rank == 8) break;
        }
        if (rank < 8) return false;
    }
    return true;
}
}

int main() {
    std::ios::sync_with_stdio(false);
    for (int split = 0; split < 4; ++split) {
        int retried = 0;
        for (int n = 0; n < 16384; ++n) {
            Group block;
            std::cin.read(reinterpret_cast<char *>(block.data()), block.size());
            assert(std::cin);
            if (forty_bases(block, 0)) continue;
            ++retried;
            assert(forty_bases(block, 1) || forty_bases(block, 2));
        }
        std::cout << retried << '\n';
    }
}
