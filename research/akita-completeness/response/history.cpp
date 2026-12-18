#include "tools.hpp"

P entryAt(const History& p, int row, int slot) {
    for (const auto& [j,x] : p.S[row]) if (j==slot) return x;
    return P(2048);
}

void changedMask(const History& p, int b, int i) {
    int first = 16768+11*i;
    int row = first/256;
    auto mask = p.mask(1,row);
    int tap = 0;
    while (tap < 2048 && mask[tap]==0) ++tap;
    assert(tap < 2048 && tap%16==0 && abs(mask[tap])==1);
    P flipped = mask;
    flipped[tap] *= -1;
    int seen = 0;
    for (int j=first%256; j<first%256+11; ++j) {
        int h = 3*j-64*b;
        if (h<32 || h>=63) continue;
        ++seen;
        auto slot = entryAt(p,row,j);
        auto before = slice(p.resp,j,2048);
        P plane(3*2048);
        digits(plane,0,before,16,3,2048);
        auto physical = pack(plane);
        assert(equal(physical.begin(),physical.begin()+4096,p.S2.begin()+(64*b+h)*2048));
        auto x = convolution(mask,slot);
        auto y = convolution(flipped,slot);
        for (int t=0; t<2048; ++t) {
            int index = (t+tap)%2048;
            Z alternative = before[index]-x[index]+y[index];
            Z residue = (plane[index]+16*plane[index+2048]-alternative+65536)%256;
            if (residue>=128) residue-=256;
            Z sign = (t+tap>=2048 ? -1 : 1)*mask[tap];
            assert(residue==2*sign*slot[t]);
        }
    }
    assert(seen==(b==7 ? 11 : 10));
    cout<<"block "<<b<<" low and middle pairs "<<seen*2048<<endl;
}

Z energy(const History& p, int b, int a, int n) {
    auto t = linear(p.setup,slice(p.S2,b,1024*128),1024,10);
    P data(8*n*128);
    P raw(t.begin()+a*128,t.begin()+(a+n)*128);
    digits(data,0,raw,16,8,128);
    auto encoded = pack(data);
    Z norm=0, score=0;
    for (size_t i=0; i<data.size(); ++i) {
        norm += encoded[i]*encoded[i];
        score += (i%4 ? 2 : 1)*data[i]*data[i];
    }
    assert(score==norm);
    return norm;
}

void boundary(const History& p) {
    int start = 29*1024*128;
    P raw(p.T.begin()+108*2048+1024,p.T.end());
    P data(8*raw.size());
    digits(data,0,raw,16,8,256);
    auto packed = pack(data);
    assert(equal(packed.begin(),packed.end(),p.S2.begin()+start));
    assert(packed.size()==12*2048);
    auto td = p.td;
    fill(td.begin()+108*8*2048,td.end(),0);
    auto diff = subtract(p.td,1,td);
    for (int j=0; j<110*8; ++j)
        assert(zero(slice(diff,j,2048))==(j<108*8));
    for (int g=0; g<4; ++g) {
        int startSlot = cuts[g]*8;
        int slots = (cuts[g+1]-cuts[g])*8;
        P group(td.begin()+startSlot*2048,td.begin()+(startSlot+slots)*2048);
        auto observed = formal(p.setup,group,256);
        assert((observed==p.B(g))==(g<3));
        for (int h=0; h<slots; ++h)
            if (!zero(slice(diff,startSlot+h,2048))) assert(g==3 && 208<=h && h<224);
    }
    cout<<"block 29 energy by part "<<energy(p,29,4,6)<<" "<<energy(p,29,0,2)<<" "<<energy(p,29,2,2)<<endl;
}

int main(int argc, char** argv) {
    assert(argc==2);
    string name=argv[1];
    auto tape=loadTape("fixture");
    History p(tape);
    assert(p.input.blocks.size()==1024 && !zero(slice(p.T,108,2048)));
    assert(zero(p.e0)==(name=="two"));
    if (name!="separate") {
        int prior=name=="two" ? 97 : 75;
        for (int j=0; j<256; ++j)
            assert(entryAt(p,prior,j)==entryAt(p,108,j));
        assert(slice(p.T,prior,2048)==slice(p.T,108,2048));
        cout<<"T1 row 108 repeats row "<<prior<<", conditional rank at most 2048"<<endl;
    }
    if (name=="repeat") {
        for (int h=32; h<640; ++h) if (h%64>=32)
            for (int j=0; j<8; ++j)
                for (int b=0; b<8; ++b) {
                    int piece=h*8+j;
                    assert(block(p,b,piece)==block(p,b,59*88+piece%88));
                }
        cout<<"all repeated compression pieces match position 59"<<endl;
    }
    array<int,4> rows={862,864,959,961};
    Z sum=0;
    for (int b=6; b<=9; ++b) {
        changedMask(p,b,rows[b-6]);
        sum+=energy(p,b,0,10);
    }
    cout<<"four response blocks energy "<<sum<<endl;
    boundary(p);
}
