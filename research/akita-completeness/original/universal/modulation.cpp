#include <array>
#include <cstdint>
#include <iostream>
using Integer = std::uint64_t;
using Total = unsigned __int128;
constexpr Integer q = (Integer(1) << 32) - 99;
constexpr Integer i = 983270775;
constexpr Integer scale = Integer(1) << 20;
std::array<Integer, 65536> table;
Integer weight(Integer t) {
    Integer x = (t << 32) / q;
    return table[x >> 16] * table[x & 65535];
}
int main() {
    if (i * i % q != q - 1) return 1;
    for (auto& value : table) {
        if (!(std::cin >> value) || value > 2 * scale) return 1;
    }
    Total total = 0;
    for (Integer t = 0, u = 0; t < q; ++t) {
        total += Total(weight(t)) * weight(u);
        u += i;
        if (u >= q) u -= q;
    }
    std::cout << Integer(total >> 64) << "\n";
    if (total >= (Total(444) << 88) / 10000) return 1;
}
