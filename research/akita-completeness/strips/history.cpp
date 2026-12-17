#include "model/moving/history.hpp"

P block(const History& p, int b, int piece) {
    auto& [start, digits0] = p.outer[b].at(piece/88);
    assert(start == (piece/88)*88);
    return slice(digits0, piece-start, 256);
}

P aggregate(const P& data, int chunk, int origin) {
    P out(256);
    for (int i=10; i>=0; --i) {
        int piece = 11*chunk+i-origin;
        if (piece >= 0 && 256*(piece+1) <= int(data.size())) {
            for (int j=0; j<256; ++j)
                out[j] = center(8*out[j]+data[piece*256+j]);
        } else {
            for (Z& x : out) x = center(8*x);
        }
    }
    return out;
}

P subtract(P v, Z a, const P& u) {
    for (size_t i=0; i<v.size(); ++i) v[i] = center(v[i] - Wide(a)*u[i]);
    return v;
}

P raw(const History& p, int b, int i) {
    auto& [origin, data] = p.outer[b].at(i/8);
    P r = aggregate(data, i, origin);
    assert(r == slice(p.earlier, 8*128*b+i, 256));
    return r;
}

void checkLive(const History& p, const string& mode) {
    ifstream first("first");
    set<int> group;
    int member;
    while (first >> member) group.insert(member);
    assert(first.eof() && group.size()==(mode=="group" ? 5 : 0));
    for (int r=0; r<5; ++r) {
        assert(!p.S[r].empty());
        assert(!zero(slice(p.T,r,2048)));
    }
    P images = slice(p.T,0,5*2048);
    P digits1(8*images.size());
    digits(digits1,0,images,16,8,256);
    auto known = digits1;
    fill_n(known.begin(),64*256,0);
    P target = slice(digits1,0,64*256);
    P source = slice(p.S2,15,1024*128);
    P openings(11*p.e0.size());
    digits(openings,0,p.e0,8,11,256);
    ifstream plan("plan");
    int a,i,count,groups=0,prior=0,bitsRead=0,moved=0;
    while (plan >> a >> i >> count) {
        assert(11*i/512==a);
        vector<pair<int,Z>> helpers(count);
        for (auto& [j,u]:helpers) {
            plan >> j >> u;
            assert(plan && i%8==j%8 && 11*j%512>=288 && 11*j%512<=501);
        }
        auto combine = [&](auto read) {
            P out = read(i);
            for (auto [j,u]:helpers) out = subtract(out,u,read(j));
            return out;
        };
        for (int b=0; b<8; b++) {
            assert(zero(combine([&](int t) {return raw(p,b,t);})));
            for (int l=0; l<11; l++)
                prior += !zero(combine([&](int t) {return block(p,b,11*t+l);}));
        }
        assert(combine([&](int t) {return slice(p.e0,t,256);}) ==
               combine([&](int t) {return aggregate(openings,t,0);}));
        auto action = [&](int t, const P& x) {
            int row = 11*t/512;
            if (row!=a) {
                if (!group.empty()) {
                    if (!group.count(a) || !group.count(row)) return P(256);
                } else if (a==0 || (row>0 && row<a)) return P(256);
            }
            P y;
            for (int h=0; h<2; ++h) {
                P z = convolution(p.mask(2,row),slice(x,h,128));
                y.insert(y.end(),z.begin(),z.end());
            }
            return y;
        };
        P fixed = combine([&](int t) {
            return action(t,pack(aggregate(known,t,512*(11*t/512)+224)));
        });
        P active = action(i,pack(aggregate(target,i,512*a+224)));
        assert(!zero(active));
        moved += !zero(fixed);
        P result = combine([&](int t) {
            return action(t,aggregate(source,t,512*(11*t/512)));
        });
        assert(result == subtract(active,-1,fixed));
        for (int l=0; l<11; l++) if (11*i+l < 256) bitsRead += 256;
        groups++;
    }
    assert(plan.eof() && groups==(mode=="group" ? 43 : mode=="cross" ? 38 : 33) && bitsRead==6400 && prior>0 && moved>0);
    cout << moved << " nonzero translations" << endl;
    cout << "five nonzero early images, " << groups << " mixed chunks, " << bitsRead << " bits" << endl;
    cout << prior << " nonzero digit differences, " << 8*groups << " raw cancellations" << endl;
}

void opposite(const History& p) {
    P opened(11*p.e0.size());
    digits(opened,0,p.e0,8,11,256);
    ofstream data("residual");
    int count=0;
    for (int c=0; c<8; ++c) {
        P prev(256);
        assert(zero(subtract(raw(p,0,59*8+c),-1,raw(p,1,59*8+c))));
        for (int l=0; l<11; ++l) {
            int piece=88*59+11*c+l;
            auto pos = block(p,1,piece), neg = block(p,0,piece);
            for (int t=0; t<256; t++) {
                Z next = (pos[t] < prev[t]-3);
                Z x = pos[t]+neg[t];
                assert(x == prev[t]-8*next);
                count += next;
                prev[t] = next;
                if (l<10) data << x << " ";
            }
            if (l<10) {
                for (auto x:slice(opened,piece,256)) data << x << " ";
                data << "\n";
            }
        }
        assert(zero(prev));
    }
    assert(count>0 && data.good());
    cout << "22528 sign-paired digits checked, " << count << " carries" << endl;
}

int main(int argc, char** argv) {
    assert(argc==2);
    History p(loadTape("fixture"));
    auto input = slice(p.S2,15,1024*128);
    auto out = linear(p.setup,input,1024,10);
    assert(p.input.blocks.size()==1024 && p.S[0].size()==6 && out.size()==1280 && !zero(out));
    if (string(argv[1])=="opposite") opposite(p);
    else checkLive(p,argv[1]);
}
