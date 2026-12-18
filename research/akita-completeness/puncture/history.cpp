#include "tools.hpp"

int shifts(const vector<P>& columns, int length) {
    int width=columns[0].size()/256;
    vector<vector<uint32_t>> matrix;
    for (const auto& p : columns) {
        assert(int(p.size())==256*width);
        for (int i=0; i<length; ++i) {
            vector<uint32_t> row(width*511);
            for (int j=0; j<256*width; ++j)
                row[(j/256)*511+i+j%256]=mod(p[j]);
            matrix.push_back(std::move(row));
        }
    }
    return pivotCount(matrix,width*511);
}

Z checkEnergy(const History& p) {
    const auto output=linear(p.setup,slice(p.S2,15,1024*128),1024,10);
    assert(output.size()==1280 && !zero(output));
    P encoded(10240);
    digits(encoded,0,output,16,8,128);
    const auto packed=pack(encoded);
    Z score=0;
    for (int row=0; row<10; ++row) {
        Z polynomial=0, norm=0;
        for (int j=0; j<1024; ++j) {
            int i=row*1024+j;
            polynomial+=(j%4 ? 2 : 1)*encoded[i]*encoded[i];
            norm+=packed[i]*packed[i];
        }
        assert(norm==polynomial);
        score+=norm;
    }
    return score;
}

int main(int argc,char** argv) {
    assert(argc==2);
    string name=argv[1];
    auto tape=loadTape("fixture");
    History p(tape);
    assert(p.input.blocks.size()==1024);
    bool anchor=false;
    for (const auto& [j,w] : p.S[1]) if (44<=j && j<50 && !zero(w)) anchor=true;
    assert(anchor);
    int sign=name=="opposite" ? -1 : 2;
    P common(2048);
    for (int j=name=="five" ? 0 : 5; j<2560; ++j)
        for (int i=0; i<2048; ++i) common[i]=center(common[i]+tape[2048*j+i]);
    for (int b=0; b<8; ++b) for (int s=59; s<128; ++s) {
        int factor=b%2 ? sign : 1;
        if (name=="five") factor=b%3==0 ? -1 : b%3;
        auto r=subtract(slice(p.earlier,128*b+s,2048),factor,common);
        if (name=="independent" && b==1) r=subtract(r,1,slice(tape,5,2048));
        assert(zero(r));
    }
    int nonzero=0, late=0;
    for (int j=0; j<1024; ++j) if (!zero(slice(p.e0,j,256))) {
        ++nonzero;
        if (j>=472) ++late;
    }
    if (name=="partial") assert(!late && nonzero && !zero(p.d0));
    else if (name=="zero") assert(!nonzero && zero(p.d0));
    else assert(late && !zero(p.d0));
    cout << "nonzero openings " << nonzero << ", late " << late
         << ", block energy " << checkEnergy(p) << endl;
    if (name=="five") {
        vector<P> selected;
        for (int c=0; c<4; ++c) for (int l=0; l<3; ++l) {
            P column;
            for (int b=0; b<3; ++b) {
                auto w=block(p,b,11*(472+c)+l);
                column.insert(column.end(),w.begin(),w.end());
            }
            selected.push_back(std::move(column));
        }
        for (int n : {256,192}) {
            int rank=shifts(selected,n);
            assert(rank>=(n==256 ? 1457 : 1263));
            cout << "three projected bands, multiplier length " << n << ", rank " << rank << endl;
        }
        return 0;
    }
    vector<P> originals, residuals, pairs;
    for (int c=0; c<8; ++c) {
        int j=472+c;
        auto x=raw(p,0,j);
        auto y=raw(p,1,j);
        assert(x==slice(common,c,256));
        originals.push_back(x);
        if (c<4) {
            P combined=x;
            combined.insert(combined.end(),y.begin(),y.end());
            pairs.push_back(std::move(combined));
        }
        for (int l=0; l<11; ++l) {
            int piece=11*j+l;
            assert(649<=piece/8 && piece/8<660);
            residuals.push_back(subtract(block(p,1,piece),sign,block(p,0,piece)));
        }
    }
    for (int n : {256,192}) {
        int rank;
        if (name=="independent") {
            rank=shifts(pairs,n);
            assert(rank>=(n==256 ? 1016 : 760));
        } else {
            vector<P> selected;
            for (int j : {0,11,22,33}) selected.push_back(residuals[j]);
            int rawRank=shifts({originals[0],originals[1],originals[2]},n);
            int digitRank=shifts(selected,n);
            assert(rawRank>=(n==256 ? 506 : 384));
            assert(digitRank>=(n==256 ? 448 : 384));
            rank=rawRank+digitRank;
        }
        cout << "multiplier length " << n << ", witnessed helper dimension " << rank << endl;
    }
}
