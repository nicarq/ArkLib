#include "model/moving/history.hpp"

P slot(const History& p, int r, int j) {
    for (const auto& [col, value] : p.S[r])
        if (col == j) return value;
    return P(2048);
}

void checkFirst(const History& p, const P& tape, int count) {
    vector<vector<pair<int,int>>> changes(1024);
    for (auto [i,j,x] : p.input.entries) if (x != 1) {
        assert(1408 <= j && j < 2559);
        changes[i].emplace_back(j,x-1);
    }
    set<int> distinct;
    if (count == 385 || count == 181) {
        ifstream selected("selected");
        int i, j;
        while (selected >> i >> j) {
            assert(changes[i].size() == 1 && changes[i][0] == make_pair(j,1));
            assert(distinct.insert(j).second);
        }
        assert(selected.eof() && distinct.size() == 180);
        if (count == 181) {
            vector<int> first(2561,-1);
            int repeated = 0;
            for (int r = 0; r < 1024; ++r) {
                const auto& row = changes[r];
                int key = row.empty() ? 2560 : row[0].first;
                if (first[key] < 0) first[key] = r;
                else {
                    assert(slice(p.earlier,first[key],2048) == slice(p.earlier,r,2048));
                    ++repeated;
                }
            }
            assert(repeated == 843);
            cout << repeated << " repeated T0 images after the first of each type\n";
        }
    } else {
        for (const auto& row : changes) if (!row.empty()) {
            assert(row.size() == 1 && row[0].second == 1);
            assert(distinct.insert(row[0].first).second);
        }
        assert(int(distinct.size()) == count);
    }
    P common(2048), response(2048);
    vector<P> added(2560,P(2048));
    for (int j = 0; j < 2560; ++j)
        for (int k = 0; k < 2048; ++k)
            common[k] += tape[j*2048+k];
    for (int i = 0; i < 1024; ++i) {
        auto m = p.mask(0,i);
        P x = common;
        for (int k = 0; k < 2048; ++k) response[k] += m[k];
        for (auto [j,delta] : changes[i]) for (int k = 0; k < 2048; ++k) {
            x[k] += delta*tape[j*2048+k];
            added[j][k] += delta*m[k];
        }
        for (auto& v : x) v = center(v);
        assert(x == slice(p.earlier,i,2048));
        P d(11*2048);
        digits(d,0,x,8,11,256);
        for (int u = 0; u < 11; ++u) {
            int a = 16768+11*i+u;
            auto value = slot(p,a/256,a%256);
            assert(slice(d,u,2048) == value);
            int w = 8*u%11 == 10, g = (8*u+w)/11, layer = (8*u+w)%11;
            assert(layer < 10);
            for (int k = 0; k < 256; ++k) {
                Z v = x[256*g+k];
                for (int b = 0; b < layer; ++b) v = (v+4-(((v+4)%8+8)%8))/8;
                assert(value[256*w+k] == ((v+4)%8+8)%8-4);
            }
        }
    }
    for (int j : distinct) {
        int a = 6*j;
        auto z = slot(p,a/256,a%256);
        for (int k = 0; k < 2048; ++k) assert((z[k]-response[k]-added[j][k])%8 == 0);
    }
    for (int j = 195; j < 256; ++j) assert(zero(slot(p,109,j)));
    assert(!zero(p.e0) && !zero(p.d0));
    cout << distinct.size() << " tags, 1024 T0 images, 11264 native layers, nonzero opening and D0\n";
}

void checkSecond(const History& p) {
    P values;
    for (int b = 0; b < 4; ++b) {
        auto z = reduced(p.B(b));
        values.insert(values.end(),z.begin(),z.end());
    }
    P payload = bits(values);
    assert(payload == p.f1);
    auto opening = bits(reduced(p.d1));
    payload.insert(payload.end(),opening.begin(),opening.end());
    P encoded = pack(payload);
    assert(encoded.size() == 20*2048);
    auto at = p.S2.begin()+(29*64+27)*2048;
    assert(equal(encoded.begin(),encoded.end(),at));
    assert(!equal(encoded.begin(),encoded.end(),at-2048));
    for (int j = 53; j < 64; ++j) assert(zero(slice(p.S2,29*64+j,2048)));
    int checked = 0;
    for (int start : {27,55,82}) for (int i = 10; i < 27; ++i) {
        P projected(8*2048);
        digits(projected,0,slice(p.T,start+i,2048),16,8,256);
        for (int j = 0; j < 8; ++j) {
            assert(slice(projected,j,2048) == slice(p.td,8*start+8*i+j,2048));
            ++checked;
        }
    }
    cout << checked << " B1 source slots, " << encoded.size() << " binary coefficients and offset control\n";
}

int main(int argc, char** argv) {
    assert(argc == 2);
    auto tape = loadTape("fixture");
    History p(tape);
    checkFirst(p,tape,stoi(argv[1]));
    checkSecond(p);
}
