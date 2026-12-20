#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

namespace {
constexpr uint64_t q = (uint64_t{1} << 32) - 99;
constexpr uint64_t sigma = 983270775;
constexpr unsigned bits = 18;
constexpr unsigned cells = 1u << bits;
constexpr unsigned bins = 1u << 20;
constexpr unsigned workers = 6;
using Table = std::array<uint16_t, cells>;

uint64_t fraction(uint64_t x) {
    const auto r = x * 99 % q;
    const auto top = x + x * 99 / q;
    const auto low = r + r * 99 / q;
    return (top << 32) | low;
}

unsigned indexSum(const Table& table, uint64_t x) {
    auto z = fraction(x);
    unsigned sum = 0;
    for (unsigned j = 0; j < 8; ++j) {
        sum += table[z >> (64 - bits)];
        z <<= 4;
    }
    return sum;
}

void enumerate(const Table& table, std::vector<uint32_t>& counts, unsigned id) {
    const auto begin = 1 + (q / 2) * id / workers;
    const auto end = 1 + (q / 2) * (id + 1) / workers;
    auto y = sigma * begin % q;
    for (uint64_t x = begin; x < end; ++x) {
        if (y <= q / 2) ++counts[indexSum(table, x) + indexSum(table, y)];
        y += sigma;
        if (y >= q) y -= q;
    }
}
}

int main() {
    static_assert(sigma * sigma % q == q - 1);
    Table table{};
    if (std::fread(table.data(), sizeof(uint16_t), cells, stdin) != cells) return 1;
    for (unsigned i = 0; i < cells; ++i) assert(table[i] == table[cells - 1 - i]);
    std::array<std::vector<uint32_t>, workers> counts;
    std::array<std::thread, workers> threads;
    for (unsigned i = 0; i < workers; ++i) {
        counts[i].resize(bins);
        threads[i] = std::thread([&, i] { enumerate(table, counts[i], i); });
    }
    for (auto& thread : threads) thread.join();
    for (unsigned i = 1; i < workers; ++i)
        for (unsigned j = 0; j < bins; ++j) counts[0][j] += counts[i][j];
    if (std::fwrite(counts[0].data(), sizeof(uint32_t), bins, stdout) != bins) return 1;
}
