#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Scalar = std::uint64_t;
using Vector = std::array<Scalar, 12>;
constexpr Scalar q = 4294967197ULL;
constexpr int max_period = 20;
constexpr int vertices = 6 * max_period + 22;

Scalar inverse(Scalar x) {
    Scalar result = 1;
    for (auto n = q - 2; n; n >>= 1) {
        if (n & 1)
            result = result * x % q;
        x = x * x % q;
    }
    return result;
}

Scalar sign(int mask, int label) { return (mask >> (label % 16)) & 1 ? q - 1 : 1; }

struct Basis {
    std::array<Vector, 12> rows{};
    int rank = 0;

    void insert(Vector x) {
        for (int i = 0; i < 12; ++i) {
            if (!x[i])
                continue;
            if (!rows[i][i]) {
                auto scale = inverse(x[i]);
                for (int j = i; j < 12; ++j)
                    rows[i][j] = scale * x[j] % q;
                ++rank;
                return;
            }
            auto scale = x[i];
            for (int j = i; j < 12; ++j)
                x[j] = (x[j] + q - scale * rows[i][j] % q) % q;
        }
    }
};

struct Incidence {
    std::array<int, vertices> parent;
    std::array<Vector, vertices> potential{};

    Incidence() { std::iota(parent.begin(), parent.end(), 0); }

    bool cycle(int left, int right, Vector &x) {
        while (parent[left] != left) {
            for (int j = 0; j < 12; ++j)
                x[j] = (x[j] + q - potential[left][j]) % q;
            left = parent[left];
        }
        while (parent[right] != right) {
            for (int j = 0; j < 12; ++j)
                x[j] = (x[j] + potential[right][j]) % q;
            right = parent[right];
        }
        if (left == right)
            return true;
        parent[left] = right;
        potential[left] = x;
        return false;
    }
};

struct Entry {
    int left;
    int right;
    int row;
    int label;
    int boundary;
};

struct Geometry {
    int period;
    int output;
    std::vector<int> visible;
    std::array<std::vector<Entry>, 11> leading;

    Geometry(int p, int a, bool trim) : period(p), output(a) {
        assert(0 <= p && p <= max_period);
        int n = p ? 6 * p : 1;
        for (int j = 0; j < 256; ++j) {
            int offset = j - 64 * a;
            bool strip = 4 <= offset && offset < 12;
            bool used = 0 <= offset && offset < 53;
            if (strip)
                visible.push_back(j);
            if (j < 16 || used || (216 <= j && j < 224) || (trim && j == 181))
                continue;
            visible.push_back(j);
            for (int u = 0; u < 11; ++u) {
                int k = 66 * 256 + j - 16768 - u;
                int row = 0;
                while (k % 11) {
                    ++row;
                    k += 256;
                }
                int b = 65 * 256 + j - 16768 - u;
                int boundary = b >= 0 && b % 11 == 0 ? b / 11 : -1;
                assert(row <= 10);
                leading[u].push_back({j % n, n + j % 22, row, k / 11, boundary});
            }
        }
    }

    int template_bound(int mask) const {
        if (period)
            return mask == 0 || mask == 0x5555 ? 1 : 12;
        int count = 1;
        for (int r = 66; r <= 76; ++r) {
            std::array<Scalar, 22> seen{};
            for (int j : visible) {
                auto value = sign(mask, (256 * r + j - 16768) / 11);
                auto &old = seen[j % 22];
                if (old && old != value) {
                    ++count;
                    break;
                }
                old = value;
            }
        }
        return count;
    }

    int witness(int mask) const {
        int limit = output == 0 ? 3 : 4;
        if (period == 20 && output == 1)
            ++limit;
        int target = template_bound(mask) + (period ? 0 : 3) - limit;
        if (target <= 0)
            return 0;
        for (int slot = 0; slot < 11; ++slot) {
            Incidence graph;
            Basis basis;
            for (auto tap : leading[slot]) {
                Vector x{};
                x[tap.row] = sign(mask, tap.label);
                if (tap.boundary >= 0)
                    x[11] = sign(mask, tap.boundary);
                if (graph.cycle(tap.left, tap.right, x))
                    basis.insert(x);
                if (basis.rank >= target)
                    return slot;
            }
        }
        return -1;
    }
};

int main() {
    for (int p : {0, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20}) {
        for (int a = 0; a < 4; ++a) {
            Geometry ordinary(p, a, false);
            Geometry trimmed(p, a, true);
            std::array<int, 12> counts{};
            for (int mask = 0; mask < 32768; ++mask) {
                int slot = ordinary.witness(mask);
                if (slot < 0) {
                    if (a != 2 || trimmed.witness(mask) < 0) {
                        std::cerr << "missing " << p << ' ' << a << ' ' << mask << '\n';
                        return 1;
                    }
                    slot = 11;
                }
                ++counts[slot];
            }
            std::cout << p << ' ' << a;
            for (auto count : counts)
                std::cout << ' ' << count;
            std::cout << '\n';
        }
    }
}
