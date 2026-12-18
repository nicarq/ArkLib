#include <array>
#include <cstdint>
#include <iostream>

using Row = std::array<int, 128>;
using Block = std::array<Row, 256>;

std::int64_t shifted_product(const Block &left, const Block &right, int shift) {
    std::int64_t sum = 0;
    for (int j = 0; j < 256; ++j) {
        int value = 0;
        for (int t = shift; t < 128; ++t)
            value += left[j][t] * right[j][t - shift];
        for (int t = 0; t < shift; ++t)
            value -= left[j][t] * right[j][128 + t - shift];
        sum += value;
    }
    return sum;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    static std::array<Block, 8> blocks;
    for (int i = 0; i < 1972; ++i) {
        const int cap = i < 1780 ? 32 : 2;
        int energy = 0;
        for (auto &x : blocks[i / 256][i % 256]) {
            if (!(std::cin >> x) || x < -cap || x > cap)
                return 1;
            energy += x*x;
        }
        if (energy > (i < 1780 ? 57344 : 224))
            return 2;
    }
    std::cin >> std::ws;
    if (!std::cin.eof())
        return 3;
    std::int64_t energy = 0;
    __int128 diagonal = 0, cross = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j <= i; ++j)
            for (int shift = 0; shift < 128; ++shift) {
                const auto dot = shifted_product(blocks[i], blocks[j], shift);
                const __int128 norm = static_cast<__int128>(128) * dot * dot;
                if (i != j)
                    cross += 2 * norm;
                else if (shift != 0)
                    diagonal += norm;
                else
                    energy += dot;
            }
    if (diagonal > INT64_MAX || cross > INT64_MAX)
        return 4;
    std::cout << energy << ' ' << static_cast<std::int64_t>(diagonal) << ' '
              << static_cast<std::int64_t>(cross) << '\n';
}
