#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using Int = std::int64_t;
using Row = std::array<int, 512>;
constexpr Int budget = 499200000000;
constexpr int width = 1219;
std::array<std::array<Int, width>, 512> price;
Row slope;
struct Step {
    Row energy{};
    int middle = 0;
};
Step step[31][32];
bool backwards;

struct Path : Step {
    int label = 0;
    Int score = 0;
};

void paths(int i, int end, int positives, int state, const Path &p, std::vector<Path> &out) {
    if (i == end) {
        assert(positives == 0);
        out.push_back(p);
        return;
    }
    for (int bit = 0; bit <= 1; ++bit) {
        if (bit > positives || positives - bit > end - i - 1) continue;
        int next = state + 1 - 2 * bit;
        assert(0 <= next && next < 32);
        int tap = backwards ? 30 - i : i;
        const Step &d = step[tap][backwards ? state : next];
        Path q = p;
        if (bit != backwards && tap < 30) q.label ^= 1 << (tap / 5);
        q.middle += d.middle;
        for (int j = 0; j < 512; ++j) {
            q.energy[j] += d.energy[j];
            q.score += Int(d.energy[j]) * slope[j];
        }
        paths(i + 1, end, positives - bit, next, q, out);
    }
}

bool over(const Row &a, const Row &b) {
    Int cost = 0;
    for (int j = 0; j < 512; ++j) {
        int q = (a[j] + b[j] + 49) / 50;
        assert(q >= 0 && q < width);
        cost += price[j][q];
    }
    return cost > budget;
}

void count() {
    int low, high;
    Int floor, ceiling;
    std::cin >> backwards >> low >> high >> floor >> ceiling;
    for (auto &v : price) for (auto &x : v) std::cin >> x;
    for (auto &a : slope) std::cin >> a;
    for (auto &t : step) for (auto &v : t) {
        std::cin >> v.middle;
        for (auto &x : v.energy) std::cin >> x;
    }
    assert(std::cin);
    Int leaves[64]{}, hits[64]{}, checks = 0, above = 0, possible = 0;
    int split = backwards ? 16 : 15;
    for (int a = 0; a <= split; ++a) for (int b = 0; b <= 31 - split; ++b) {
        std::vector<Path> left, right;
        paths(0, split, a, a + b, {}, left);
        paths(split, 31, b, split - a + b, {}, right);
        for (const auto &p : left) for (const auto &q : right) {
            const int label = p.label ^ q.label;
            ++leaves[label];
            int z = p.middle + q.middle;
            if (z < low) continue;
            ++possible;
            if (z >= high) ++above;
            if (z >= high || p.score + q.score + floor > budget) {
                ++hits[label];
            } else if (p.score + q.score + ceiling > budget) {
                ++checks;
                hits[label] += over(p.energy, q.energy);
            }
        }
    }
    std::cout << above << ' ' << possible << ' ' << checks << '\n';
    for (int k = 0; k < 64; ++k) {
        assert(leaves[k] == (Int(1) << 25));
        std::cout << hits[k] << '\n';
    }
}
}

int main() {
    std::ios::sync_with_stdio(false);
    count();
}
