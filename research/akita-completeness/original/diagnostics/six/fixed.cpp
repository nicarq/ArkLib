#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <thread>

namespace {
constexpr int width = 930;
constexpr int cutoff = 40000;
using Form = std::array<int16_t, width>;
using Site = std::array<Form, 6>;
using Frequency = std::array<int, 4>;
int8_t grid[30][1024][128];
int16_t taps[width][2];

Site build(int j, int i) {
    Site u;
    for (int r = 0; r < 6; ++r) {
        int c = r * 512 + j;
        int v = (i + 128 - 20 * r) % 128;
        for (int t = 0; t < width; ++t) {
            auto [b, k] = taps[t];
            int s = v - k;
            int a = grid[b][c / 3][(s + 128) % 128];
            u[2 * (c % 3) + r / 3][t] = s < 0 ? -a : a;
        }
    }
    return u;
}

template<int mod>
int distance(const Site& u, Frequency h) {
    int result = 0;
    for (int t = 0; t < width; ++t) {
        int v = h[0] * u[0][t] + h[1] * u[1][t] + h[2] * u[2][t] + h[3] * u[3][t];
        int z = ((v + mod / 2) & (mod - 1)) - mod / 2;
        result += z * z;
    }
    return result;
}

struct Report {
    int high = 0;
    int axis = cutoff;
    int other = cutoff;
    int lifts = 0;
    int count = 0;
};

template<int mod>
void check(const Site& u, Frequency h, Report& a) {
    int d = distance<mod>(u, h);
    if (d >= cutoff) return;
    if constexpr (mod == 128) {
        if (h == Frequency{}) return;
        bool axis = h[0] == 0 && h[1] == 0 &&
            std::min(h[2], 128 - h[2]) + std::min(h[3], 128 - h[3]) == 1;
        auto& minimum = axis ? a.axis : a.other;
        minimum = std::min(minimum, d);
    } else {
        ++a.lifts;
        for (int mask = 0; mask < 16; ++mask) {
            auto k = h;
            for (int i = 0; i < 4; ++i) k[i] += mod * ((mask >> i) & 1);
            check<2 * mod>(u, k, a);
        }
    }
}

void run(int first, int step, Report& a) {
    for (int j = first; j < 512; j += step) {
        for (int i = 0; i < 128; ++i) {
            auto u = build(j, i);
            for (int r : {4, 5}) {
                int s = 0;
                for (int x : u[r]) s += x * x;
                a.high = std::max(a.high, s);
            }
            for (int l : {0, 16})
                for (int m : {0, 16})
                    for (int b = 0; b < 32; ++b)
                        for (int c = 0; c < 32; ++c)
                            check<32>(u, {l, m, b, c}, a);
            ++a.count;
        }
    }
}
}

int main() {
    if (std::fread(grid, sizeof grid, 1, stdin) != 1 ||
        std::fread(taps, sizeof taps, 1, stdin) != 1) return 1;
    for (auto [b, k] : taps)
        if (b < 0 || b >= 30 || k < 0 || k >= 128) return 1;
    constexpr int jobs = 10;
    std::array<std::thread, jobs> workers;
    Report data[jobs];
    for (int i = 0; i < jobs; ++i) workers[i] = std::thread(run, i, jobs, std::ref(data[i]));
    for (auto& t : workers) t.join();
    for (auto& a : data)
        std::printf("%d %d %d %d %d\n", a.count, a.high, a.axis, a.other, a.lifts);
}
