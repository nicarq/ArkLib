// Real cells of T2 block 14 (and the E1 part of block 15) as a function of the L1 opening point,
// with the setup tape, the root and every mask held fixed.
//
// Build inside a directory staged by columnlaw/fixed/stage.sh (it supplies model/, fixture, masks,
// points), after relaxing the root-size assertion in model/moving/points.hpp; see replay.sh.
// Usage: realcells <samples> <seed>   (reads ./root, ./fixture, ./masks, ./points)
// Output: one line per sample and block: block, then 80 packed cell energies (10 rows x 8 planes).
#include "model/moving/history.hpp"

static P sourceBlock(const History& h, const Opening::Coins& coins, int firstRow, int rows) {
    auto w = coins.eq(30 + 11, 8), a = coins.eq(30, 4);
    P e(rows * 512);
    for (int b = 0; b < rows; b++)
        for (auto& [pos, x] : h.S[firstRow + b])
            for (int i = 0; i < 16; i++) {
                auto weight = Opening::mul(w[pos], a[i]);
                for (int j = 0; j < 128; j++)
                    if (x[16 * j + i]) {
                        auto val = Opening::scale(weight, x[16 * j + i]);
                        for (int t = 0; t < 4; t++) {
                            int index = b * 512 + 128 * t + j;
                            e[index] = center(e[index] + val[t]);
                        }
                    }
            }
    P d(rows * 512 * 8);
    digits(d, 0, e, 16, 8, 256);
    return pack(d);
}

static void energies(const History& h, const P& block, int label) {
    P image = linear(h.setup, block, 1024, 10);
    P planes(10 * 128 * 8);
    digits(planes, 0, image, 16, 8, 128);
    planes = pack(planes);
    cout << label;
    for (int a = 0; a < 10; a++)
        for (int d = 0; d < 8; d++) {
            Z s = 0;
            for (int k = 0; k < 128; k++) {
                Z v = planes[(a * 8 + d) * 128 + k];
                s += v * v;
            }
            cout << ' ' << s;
        }
    cout << '\n';
}

int main(int argc, char** argv) {
    assert(argc == 3);
    int samples = atoi(argv[1]);
    mt19937_64 rng(atoll(argv[2]));
    History h(loadTape("fixture"));
    P b14 = sourceBlock(h, h.coins, 64, 32);
    assert(b14 == slice(h.S2, 14, 1024 * 128));
    P b15 = slice(h.S2, 15, 1024 * 128);
    P head = sourceBlock(h, h.coins, 96, 14);
    assert(head == P(b15.begin(), b15.begin() + head.size()));
    cerr << "history built, archived point reproduces blocks 14 and 15" << endl;
    Opening::Coins coins = h.coins;
    for (int s = 0; s < samples; s++) {
        for (int i = 30; i < 49; i++)
            for (auto& x : coins.coords[i]) x = center(rng() % q);
        energies(h, sourceBlock(h, coins, 64, 32), 14);
        head = sourceBlock(h, coins, 96, 14);
        copy(head.begin(), head.end(), b15.begin());
        energies(h, b15, 15);
        cout.flush();
    }
}
