#include "moving/points.hpp"
#include <filesystem>

namespace {
constexpr int row = 68, band = 1, column = 72, width = 2048;
constexpr int first = 2 * (row - 64);
static_assert(column == 64 * band + first);
static_assert((16768 + 11 * column) / 256 == row);

P difference(const P& x, const P& y) {
    assert(x.size() == y.size());
    P z(x.size());
    for (size_t i = 0; i < x.size(); ++i) z[i] = center(x[i] - y[i]);
    return z;
}

P cross(const array<P, 4>& z) {
    return difference(difference(z[3], z[1]), difference(z[2], z[0]));
}

P source(const P& tape, const Opening::Coins& coins, int shift) {
    Prefix prefix;
    for (int j = 0; j < 710; ++j) {
        P raw = slice(tape, j % 300, width);
        if (zero(raw)) continue;
        if (shift != 0) {
            P moved(width);
            for (int k = 0; k < width; ++k) {
                int i = (k + shift) % width;
                moved[i] = center(raw[k] + (k + shift < width ? raw[i] : -raw[i]));
            }
            raw = std::move(moved);
        }
        P decomposed(width * 11);
        digits(decomposed, 0, raw, 8, 11, 256);
        for (int k = 0; k < 11; ++k) {
            int h = 16768 + 11 * j + k;
            prefix.S[h / 256].emplace_back(h % 256, slice(decomposed, k, width));
        }
    }
    auto e = coins.nextPartials(prefix);
    auto block = slice(e, 2, 32 * 512);
    P s(1024 * 128);
    digits(s, 0, block, 16, 8, 256);
    return s;
}

void verify(const Opening::Coins& coins, int shift) {
    mt19937_64 gen(60451);
    P fixed(640 * width), x(fixed.size()), b(fixed.size());
    for (int j : {0, 71, 72, 73, 74, 213, 299}) {
        for (int i = 0; i < width; ++i) fixed[j * width + i] = center(gen() % q);
    }
    for (int i = 0; i < 128; ++i) x[column * width + i] = center(gen() % q);
    for (int c : {column, column + 1}) {
        for (int i = 0; i < width; ++i) if (i % 256 >= 128) b[c * width + i] = center(gen() % q);
    }
    array<P, 4> digitsByRun, s, out;
    for (int sample = 0; sample < 4; ++sample) {
        auto tape = fixed;
        for (size_t i = 0; i < fixed.size(); ++i) {
            tape[i] = center(fixed[i] + (sample & 1 ? x[i] : 0) + (sample & 2 ? b[i] : 0));
        }
        digitsByRun[sample] = source(tape, coins, shift);
        s[sample] = pack(digitsByRun[sample]);
        out[sample] = linear(tape, s[sample], 1024, 10);
    }
    if (shift == 1) {
        assert(!zero(cross(s)));
        cout << "shift 1 fails the source split" << endl;
        return;
    }
    assert(zero(cross(s)));
    for (int i = 0; i < 1024 * 128; ++i) {
        int other = i % 16 < 8 ? 2 : 1;
        assert(digitsByRun[0][i] == digitsByRun[other][i]);
    }
    P forward = linear(b, difference(s[1], s[0]), 1024, 10);
    P backward = linear(x, difference(s[2], s[0]), 1024, 10);
    assert(!zero(forward) && !zero(backward));
    assert(difference(cross(out), forward) == backward);
    cout << "shift " << shift << " source split exact, both directions nonzero, mixed identity exact" << endl;
}
}

int main() {
    if (filesystem::exists("points")) return 1;
    ofstream stream("points", ios::binary);
    mt19937_64 gen(56117);
    for (int i = 0; i < 400; ++i) {
        uint32_t word = gen() % q;
        stream.write(reinterpret_cast<const char*>(&word), sizeof(word));
    }
    stream.close();
    assert(stream.good());
    Opening::Coins coins;
    filesystem::remove("points");
    for (int shift : {0, 256, 1}) verify(coins, shift);
}
