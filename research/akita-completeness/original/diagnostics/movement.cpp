#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

namespace {
using I = std::int64_t;
constexpr I unit = I{1} << 36;
constexpr int signs = 930;
constexpr int workers = 6;
std::int8_t grid[30][1024][128];
std::int16_t taps[signs][3];
I values[signs + 1][2][3][512];

struct State {
    I lo[128], mid[128], high[128], square[128];

    void terminal(int parity) {
        for (int i = 0; i < 128; ++i) {
            int y = 2 * i + parity;
            int l = (y + 8) % 16 - 8;
            int m = (y + 136) / 16 % 16 - 8;
            int h = (y + 136) / 256;
            lo[i] = unit * l * l;
            mid[i] = unit * m * m;
            high[i] = unit * h;
            square[i] = unit * h * h;
        }
    }

    void average(const State &s, int a, int parity) {
        int left = (parity - a + 256) / 2 - 128;
        int right = (parity + a) / 2;
        for (int i = 0; i < 128; ++i) {
            int x = (i + left + 128) % 128;
            int y = (i + right) % 128;
            I q = -(i + left < 0), r = i + right >= 128;
            lo[i] = (s.lo[x] + s.lo[y]) / 2;
            mid[i] = (s.mid[x] + s.mid[y]) / 2;
            high[i] = (s.high[x] + s.high[y] + (q + r) * unit) >> 1;
            square[i] = ((s.square[x] + s.square[y] + (r - q) * unit) >> 1)
                      + q * s.high[x] + r * s.high[y];
        }
    }

    void add(int k, int side, int t, I w, int y) const {
        int i = ((y % 256 + 256) % 256) / 2;
        I q = ((y % 256 + 256) % 256 - y) / -256;
        values[k][side][0][3*t % 512] += w * lo[i];
        values[k][side][1][(3*t+1) % 512] += w * mid[i];
        values[k][side][2][(3*t+2) % 512] += w * (square[i] + 2*q*high[i] + q*q*unit);
    }
};

void solve(int id) {
    for (int t = id; t < 512; t += workers) {
        for (int pos : {t, t + 512}) {
            for (int i = 0; i < 128; ++i) {
                std::array<int, signs> coeff;
                int y = 0;
                for (int k = 0; k < signs; ++k) {
                    auto [row, shift, orientation] = taps[k];
                    int x = grid[row][pos][(128 + i - shift) % 128];
                    coeff[k] = orientation * (i < shift ? -x : x);
                    y += coeff[k];
                }
                I w = i % 4 == 0 ? 1 : 2;
                State data[2];
                int current = 0;
                data[0].terminal(std::abs(y) % 2);
                for (int k = signs - 1; k >= 0; --k) {
                    data[current].add(k + 1, 0, t, w, y);
                    data[current].add(k + 1, 1, t, w, y - 2 * coeff[k]);
                    if (coeff[k] != 0) {
                        y -= coeff[k];
                        data[1-current].average(data[current], std::abs(coeff[k]), std::abs(y) % 2);
                        current = 1 - current;
                    }
                }
                assert(y == 0);
                data[current].add(0, 0, t, w, 0);
            }
        }
    }
}
}

int main() {
    if (std::fread(grid, sizeof grid, 1, stdin) != 1 ||
        std::fread(taps, sizeof taps, 1, stdin) != 1) return 1;
    for (auto [r, a, e] : taps) {
        if (r < 0 || r >= 30 || a < 0 || a >= 128 || std::abs(e) != 1) return 1;
    }
    for (const auto &row : grid)
        for (const auto &cell : row)
            for (auto x : cell) if (std::abs(x) > 16) return 1;
    std::vector<std::thread> pool;
    for (int i = 0; i < workers; ++i) pool.emplace_back(solve, i);
    for (auto &worker : pool) worker.join();
    return std::fwrite(values, sizeof values, 1, stdout) == 1 ? 0 : 1;
}
