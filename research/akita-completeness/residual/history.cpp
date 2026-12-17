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

bool group(int a) {
    return a>0 && a<10 && a!=5;
}

void equations(const History& p, const string& mode) {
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
    int a,i,count,targets=0,prior=0,moved=0;
    bool extra = mode=="eleven";
    array<array<P,2>,2> minor,leading;
    int h0=0;
    if (extra) {
        ifstream pivot("pivot");
        pivot >> h0;
        assert(pivot && h0>=288 && h0<352);
    }
    set<int> checked;
    while (plan >> a >> i >> count) {
        bool primary=a<10;
        if (primary) assert(11*i/512==a && 11*i>=256 && 11*i%512>=224 && 11*i%512<=277);
        else assert(extra && 11*i>=5120 && a<12);
        checked.insert(a);
        vector<pair<int,Z>> helpers(count);
        for (auto& [j,u]:helpers) {
            plan >> j >> u;
            assert(plan && (extra || i%8==j%8) && j<1024);
            assert(11*j>=5120 || ((extra || group(11*j/512)) && 11*j%512>=288 && 11*j%512<=501));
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
        assert(zero(combine([&](int t) {return slice(p.e0,t,256);})));
        assert(zero(combine([&](int t) {return aggregate(openings,t,0);})));
        auto action = [&](int t, const P& x) {
            int row = 11*t/512;
            if (row>=10 || (!extra && t!=i && (!group(a) || !group(row)))) return P(256);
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
        assert(primary!=zero(active));
        if (!primary) {
            for (int r:{0,5}) {
                auto coefficient = [&](const P& data) {
                    return combine([&](int t) {
                        if (11*t/512!=r) return P(128);
                        return slice(aggregate(data,t,512*r),0,128);
                    });
                };
                P unit(512*256);
                unit[256*h0]=1;
                minor[a-10][r/5]=coefficient(source);
                leading[a-10][r/5]=coefficient(unit);
            }
        }
        moved += !zero(fixed);
        P result = combine([&](int t) {
            return action(t,aggregate(source,t,512*(11*t/512)));
        });
        assert(result == subtract(active,-1,fixed));
        targets++;
    }
    assert(plan.eof() && checked.size()==10 && targets==(mode=="seven" ? 10 : 42) && prior>0);
    if (extra) {
        for (const auto& matrix:{minor,leading}) {
            auto det=subtract(convolution(matrix[0][0],matrix[1][1]),1,convolution(matrix[0][1],matrix[1][0]));
            for (auto s:{ii,q-ii}) {
                Field::root=s;
                assert(!Field::null(Field::project(det,0)));
            }
        }
        cout << "sample and leading determinants are units on both factors" << endl;
    }
    cout << moved << " nonzero translations, " << prior << " nonzero digit differences" << endl;
    cout << targets << " openings and " << 8*targets << " raw bands cancelled" << endl;
}

void populated(const History& p) {
    P source = slice(p.S2,15,1024*128);
    P image = slice(p.T,1,2048);
    assert(!zero(image));
    P planes(2048*8);
    digits(planes,0,image,16,8,256);
    int equal=0, nonzero=0;
    for (int a=0; a<10; a++) {
        int j = 36+64*a, k = j+6;
        if (j<256) {
            for (int r=0; r<5; r++) {
                P x(2048), y(2048);
                for (auto& [s,v]:p.S[r]) {
                    if (s==j) x=v;
                    if (s==k) y=v;
                }
                assert(x==y);
                nonzero+=!zero(x);
                equal++;
            }
        }
        for (int h:{j,k}) {
            for (int b=0; b<8; b++) {
                for (int d=0; d<8; d++)
                    assert(block(p,b,8*h+d)==block(p,b,8*(h+704)+d));
            }
            assert(slice(source,h%64,2048)==pack(slice(planes,h-j,2048)));
        }
        assert(slice(source,j%64,2048)!=slice(source,k%64,2048));
    }
    assert(equal==20 && nonzero>0);
    cout << equal << " matched response positions, " << nonzero << " nonzero" << endl;
    cout << "1280 equal compression pieces, 20 packed input groups" << endl;
}

void alignment(const History& p) {
    auto source=slice(p.S2,15,1024*128);
    int pairs=0;
    for (int r:{0,3}) {
        P image=slice(p.T,r,2048);
        P encoded(image.size()*8);
        digits(encoded,0,image,16,8,256);
        assert(!zero(image));
        for (int h=0;h<8;h++)
            assert(slice(source,28+8*r+h,2048)==pack(slice(encoded,h,2048)));
        P planes(256*2048);
        for (auto& [j,x]:p.S[r]) put(planes,j,x);
        for (int k=0;k<42;k++) {
            P z(2048);
            for (int d=5;d>=0;d--)
                z=subtract(slice(planes,6*k+d,2048),-8,z);
            P direct(2048);
            int col=k+128*(r/3);
            for (int b=0;b<1024;b++) {
                auto entry=p.input.entries.at(b*2560+col);
                assert(entry.b==b && entry.k==col && entry.s==1+(b==col));
                direct=subtract(direct,-entry.s,p.mask(0,b));
            }
            assert(z==direct);
            pairs++;
        }
    }
    for (int a=0;a<10;a++) {
        set<int> localRows;
        for (int h:{28,52}) for (int j=64*a+h;j<64*a+h+8;j++) {
            for (int b=0;b<8;b++) {
                localRows.insert(128*b+j/11);
                for (int d=0;d<8;d++) assert(block(p,b,8*j+d).size()==256);
            }
        }
        assert(localRows.size()<=32);
    }
    assert(pairs==84);
    cout << "84 raw responses recovered from aligned digits, 16 packed groups, all ten projections" << endl;
}

int pivotCount(vector<vector<uint32_t>>& a, int end) {
    int r=0;
    for (int k=0;k<end;k++) {
        int i=r;
        while (i<int(a.size()) && !a[i][k]) ++i;
        if (i==int(a.size())) continue;
        swap(a[r],a[i]);
        Z u=inv(a[r][k]);
        for (int j=k;j<end;j++) a[r][j]=mult(a[r][j],u);
        for (int t=r+1;t<int(a.size());t++) if (a[t][k]) {
            U w=q-a[t][k];
            for (int j=k;j<end;j++) a[t][j]=(a[t][j]+w*a[r][j])%U(q);
        }
        r++;
    }
    return r;
}

void late(const History& p) {
    auto tape=loadTape("fixture");
    for (int b=1;b<1024;b++) {
        assert(subtract(slice(p.earlier,b,2048),1,slice(p.earlier,0,2048))==
            subtract(slice(tape,b,2048),1,slice(tape,0,2048)));
    }
    P openings(11*p.e0.size());
    digits(openings,0,p.e0,8,11,256);
    vector<vector<uint32_t>> a;
    for (int s=94;s<128;s++) for (int t=0;t<8;t++) for (int l=0;l<10;l++) {
        int h=88*s+11*t+l;
        assert(h/8>=1024 && h/8<1408);
        auto e=slice(openings,h,256);
        vector<uint32_t> row;
        for (int k=0;k<256;k++) {
            if (k%64==0) row.push_back(mod(e[k]));
            else assert(e[k]==0);
        }
        for (int b=0;b<8;b++) for (auto v:block(p,b,h)) {
            assert(v>=-4 && v<=3);
            row.push_back(mod(v));
        }
        assert(row.size()==2052);
        a.push_back(std::move(row));
    }
    assert(a.size()==2720);
    auto opening=a;
    int m=pivotCount(opening,4);
    int n=pivotCount(a,2052);
    assert(n==m+2048);
    cout << "all 1023 root differences fixed, 2720 late pieces, rank " << m << " to " << n << endl;
    cout << "2048 independent coefficient directions modulo the ordinary opening" << endl;
}

int main(int argc, char** argv) {
    assert(argc==2);
    History p(loadTape("fixture"));
    auto input = slice(p.S2,15,1024*128);
    auto out = linear(p.setup,input,1024,10);
    assert(p.input.blocks.size()==1024 && out.size()==1280 && !zero(out));
    if (string(argv[1])=="late") late(p);
    else if (string(argv[1])=="aligned") alignment(p);
    else if (string(argv[1])=="occupied") populated(p);
    else equations(p,argv[1]);
}
