#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <utility>
#include <vector>

using Word = std::uint64_t;
constexpr Word q = (Word{1} << 32) - 99;
constexpr int columns = 32 * 33 / 2;
using Lane = std::array<Word, 32>;
using Cube = std::array<Lane, 512>;
using Row = std::array<Word, columns>;

Word add(Word a, Word b) { return a + b < q ? a + b : a + b - q; }
Word sub(Word a, Word b) { return a >= b ? a - b : a + q - b; }
Word mul(Word a, Word b) { return (a * b) % q; }

Word inverse(Word a) {
    Word result = 1;
    for (Word e = q-2; e; e >>= 1) {
        if (e & 1) result = mul(result, a);
        a = mul(a, a);
    }
    return result;
}

int rank(std::vector<Row> &m) {
    int top = 0;
    for (int c = 0; c < columns; ++c) {
        int pivot = top;
        while (pivot < int(m.size()) && !m[pivot][c]) ++pivot;
        if (pivot == int(m.size())) continue;
        std::swap(m[top], m[pivot]);
        Word inv = inverse(m[top][c]);
        for (int j = c; j < columns; ++j) m[top][j] = mul(m[top][j], inv);
        assert(m[top][c] == 1);
        for (int i = top+1; i < int(m.size()); ++i) {
            Word a = m[i][c];
            if (!a) continue;
            for (int j = c; j < columns; ++j) m[i][j] = sub(m[i][j], mul(m[top][j], a));
        }
        ++top;
    }
    return top;
}

int test(const Cube &f, int a, int b, int c) {
    std::array<int, 6> rest{};
    int count = 0;
    for (int j = 0; j < 9; ++j)
        if (j != a && j != b && j != c) rest[count++] = j;
    assert(count == 6);
    std::vector<Row> m(729);
    for (int n = 0; n < 729; ++n) {
        std::array<Lane, 4> u{};
        for (int v = 0; v < 64; ++v) {
            int idx = 0, code = n;
            Word weight = 1;
            for (int j = 0; j < 6; ++j) {
                Word t = code % 3;
                code /= 3;
                bool bit = (v >> j) & 1;
                weight = mul(weight, bit ? t : sub(1,t));
                if (!weight) break;
                if (bit) idx |= 1 << rest[j];
            }
            if (!weight) continue;
            for (int face = 0; face < 4; ++face) {
                int i = idx | ((face & 1) << b) | ((face >> 1) << c);
                int k = i | (1 << a);
                for (int r = 0; r < 32; ++r)
                    u[face][r] = add(u[face][r], mul(weight, sub(f[k][r],f[i][r])));
            }
        }
        auto term = [&](int j, int k) {
            return sub(mul(u[0][j],u[3][k]),mul(u[1][j],u[2][k]));
        };
        int col = 0;
        for (int j = 0; j < 32; ++j)
            for (int k = j; k < 32; ++k)
                m[n][col++] = j == k ? term(j,k) : add(term(j,k),term(k,j));
        assert(col == columns);
    }
    return rank(m);
}

int main() {
    std::mt19937_64 gen(24980000);
    Cube f{};
    for (auto &y : f)
        for (auto &v : y) v = sub(gen() % 16,8);
    for (int expected : {528,1,0}) {
        if (expected == 1)
            for (auto &y : f)
                for (int j = 1; j < 32; ++j) y[j] = mul(j+1,y[0]);
        if (expected == 0) f = {};
        for (int i = 1; i <= 8; ++i) {
            int r = i == 1 ? test(f,2,0,1) : test(f,0,1,i);
            std::cout << expected << " " << i << " " << r << "\n";
            assert(r == expected);
        }
    }
}
