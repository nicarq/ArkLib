#include "model/moving/history.hpp"

P slot(const History& h, int row, int column) {
    for (const auto& [j, x] : h.S[row]) if (j == column) return x;
    return P(2048);
}

void early(const History& h) {
    for (Z sign : {ii, q-ii}) for (int start : {18, 132}) {
        Field::root = sign;
        Field::Basis basis;
        for (int i = 0; i < 60; ++i) {
            vector<Field::K> row;
            for (int j = 0; j < 60; ++j) {
                P x = slot(h, i, start + 2*j);
                P y(128);
                for (int k = 0; k < 2048; ++k) {
                    if (k%32) assert(!x[k]);
                    else y[k/16] = x[k];
                }
                row.push_back(Field::project(y, 0));
            }
            assert(basis.insert(row) && basis.pivots.back() == i);
        }
        assert(!basis.insert(basis.rows[0]));
        cout << "sign " << sign << ", start " << start << ", 60 nonzero leading minors\n";
    }
}

void images(const History& h) {
    assert(h.input.blocks.size() == 1024);
    P sum(2048);
    for (int i = 0; i < 1024; ++i) {
        P raw = slice(h.earlier, i, 2048);
        if (i < 1002) {
            for (int j = 0; j < 2048; ++j) sum[j] += raw[j];
        } else if (i > 1002) {
            int drop = i-1003;
            for (int j = 0; j < 2048; ++j) {
                assert(center(sum[j] - (1001-drop)*h.earlier[1002*2048+j]) == raw[j]);
                sum[j] -= h.earlier[drop*2048+j];
            }
        }
        P d(11*2048);
        digits(d, 0, raw, 8, 11, 256);
        for (int k = 0; k < 11; ++k) {
            int x = 16768+11*i+k;
            assert(slice(d,k,2048) == slot(h,x/256,x%256));
        }
    }
    assert(!zero(h.e0) && !zero(h.d0) && !zero(h.d1));
    cout << "21 relations over 2048 coefficients, 11264 T0 slots, nonzero openings\n";
}

void bands(const History& h) {
    for (int b = 0; b < 4; ++b) for (int i = 11; i < 27; ++i) {
        int r = cuts[b]+i;
        P d(8*2048);
        digits(d,0,slice(h.T,r,2048),16,8,256);
        for (int j = 0; j < 8; ++j)
            assert(slice(d,j,2048) == slice(h.td,8*r+j,2048));
    }
    P words;
    for (int b = 0; b < 4; ++b) {
        auto v = reduced(h.B(b));
        words.insert(words.end(), v.begin(), v.end());
    }
    auto payload = bits(words);
    assert(payload == h.f1);
    auto extra = bits(reduced(h.d1));
    payload.insert(payload.end(), extra.begin(), extra.end());
    auto encoded = pack(payload);
    auto at = h.S2.begin()+(29*64+27)*2048;
    assert(encoded.size() == 40960 && equal(encoded.begin(),encoded.end(),at));
    assert(!equal(encoded.begin(),encoded.end(),at+2048));
    cout << "512 T1 input slots, 40960 bits, shifted offset fails\n";
}

void outputs(const History& h) {
    P source = slice(h.S2,29,1024*128);
    for (int a = 0; a < 4; ++a) {
        auto setup = slice(h.setup,a,1024*128);
        auto t = reduced(formal(setup,source,128));
        P d(8*128);
        digits(d,0,t,16,8,128);
        P packed = pack(d);
        for (int k = 0; k < 8; ++k) {
            auto x = slice(d,k,128);
            Z halves[2] = {}, total = 0;
            for (int j = 0; j < 128; ++j) {
                halves[j/64] += (j%4 ? 2 : 1)*x[j]*x[j];
                total += packed[k*128+j]*packed[k*128+j];
            }
            assert(total == halves[0]+halves[1]);
            assert(halves[0] <= 7168 && halves[1] <= 7168);
        }
    }
    cout << "four block 29 outputs, 32 packed energy identities\n";
}

void highResponse(const History& h) {
    P z(2048);
    for (int i = 0; i < 1024; ++i) {
        P x = h.mask(0,i);
        for (int j = 0; j < 2048; ++j) z[j] += x[j];
    }
    P entry(2048), tail(2048), delta(2048), repair(2048);
    entry[0] = entry[1] = tail[0] = delta[2047] = repair[0] = 1;
    repair[2047] = -1;
    P zeroRoot(4096), response(4096);
    accumulateProduct(zeroRoot, entry, delta);
    accumulateProduct(zeroRoot, tail, repair);
    assert(zero(reduced(zeroRoot)));
    accumulateProduct(response, convolution(z,entry), delta);
    accumulateProduct(response, z, repair);
    assert(!zero(z) && zero(reduced(response)));
    assert(slice(response,0,2048) == z && slice(response,1,2048) == z);
    cout << "polynomial variant, root unchanged, nonzero high response change\n";
}

int main() {
    History h(loadTape("fixture"));
    early(h);
    images(h);
    bands(h);
    outputs(h);
    highResponse(h);
}
