#include <array>
#include <cstdint>
#include <iostream>
using Word = std::uint64_t;
using Wide = unsigned __int128;
constexpr Word q = (Word(1) << 32) - 99;
constexpr Word i = 983270775;
std::array<Word, 262144> low;
std::array<Word, 65536> high;
Word product(Word t) {
    Word u = (t << 24) + ((99 * t) >> 8);
    Word r = low[u >> 38] * low[(u >> 26) & 262143];
    return (r * high[(u >> 16) & 65535] + 63) >> 6;
}
int main() {
    if (i * i % q != q - 1) return 1;
    for (auto& value : low) {
        if (!(std::cin >> value) || value > (Word(1) << 21)) return 1;
    }
    for (auto& value : high) {
        if (!(std::cin >> value) || value > (Word(1) << 21)) return 1;
    }
    Wide sum = 0;
    for (Word t = 1, u = i; t <= q / 2; ++t) {
        sum += Wide(product(t)) * product(u);
        u += i;
        if (u >= q) u -= q;
        if (sum >= (Wide(1) << 108) / 1000) return 1;
    }
    std::cout << Word(sum >> 76) << "\n";
}
