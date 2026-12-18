#include "tools.hpp"

using Matrix = vector<vector<uint32_t>>;

int rankOf(Matrix rows, int columns) {
    return pivotCount(rows,columns);
}

Z evaluate(const P& p, Z x) {
    Z value=0;
    for (auto it=p.rbegin(); it!=p.rend(); ++it) value=mod(Wide(x)*value+*it);
    return value;
}

int rawDirection(array<P,8> x, array<P,8> e) {
    int pivot=0;
    for (int j=0; j<256 && pivot<8; ++j) {
        int i=pivot;
        while (i<8 && !e[i][j]) ++i;
        if (i==8) continue;
        swap(e[pivot],e[i]);
        swap(x[pivot],x[i]);
        for (int t=pivot+1; t<8; ++t) {
            Z a=mult(mod(e[t][j]),inv(mod(e[pivot][j])));
            e[t]=subtract(e[t],a,e[pivot]);
            x[t]=subtract(x[t],a,x[pivot]);
        }
        ++pivot;
    }
    Matrix shifts;
    for (int i=pivot; i<8; ++i) {
        assert(zero(e[i]));
        for (int d=0; d<256; ++d) {
            vector<uint32_t> v(511);
            for (int j=0; j<256; ++j) v[j+d]=mod(x[i][j]);
            shifts.push_back(std::move(v));
        }
    }
    return rankOf(std::move(shifts),511);
}

int openingRank(const History& p, int places) {
    Matrix rows;
    for (int i : {8*59,8*64}) {
        auto x=slice(p.e0,i,256);
        assert(!zero(x));
        for (int shift=0; shift<places; ++shift) {
            vector<uint32_t> row(511);
            for (int j=0; j<256; ++j) row[shift+j]=mod(x[j]);
            rows.push_back(row);
        }
    }
    return rankOf(std::move(rows),511);
}

int tripleShifts(const History& p, const P& v) {
    Matrix shifts;
    for (int c : {0,1,4}) {
        int piece=11*(8*59+c);
        auto base=block(p,0,piece);
        for (int shift=0; shift<(c==4 ? 225 : 256); ++shift) {
            vector<uint32_t> row(1022);
            for (int b=1; b<=2; ++b) {
                auto other=block(p,b,piece);
                for (int j=0; j<256; ++j)
                    row[(b-1)*511+j+shift]=mod(Wide(v[0])*other[j]-Wide(v[b])*base[j]);
            }
            shifts.push_back(std::move(row));
        }
    }
    return rankOf(std::move(shifts),1022);
}

int main() {
    ifstream input("weights");
    P v(8);
    for (auto& a:v) input >> a;
    assert(input && v[4]==1);
    int expected=set<Z>(v.begin(),v.end()).size();
    auto tape=loadTape("fixture");
    History p(tape);
    assert(p.input.blocks.size()==1024);
    auto output=linear(p.setup,slice(p.S2,15,1024*128),1024,10);
    assert(output.size()==1280 && !zero(output));
    bool anchor=false;
    for (auto& [j,w] : p.S[1]) if (44<=j && j<50 && !zero(w)) anchor=true;
    assert(anchor);
    P common(2048);
    for (int j=0; j<2560; ++j)
        for (int i=0; i<2048; ++i) common[i]=center(common[i]+tape[2048*j+i]);
    for (int b=0; b<8; ++b) for (int s=59; s<128; ++s)
        assert(zero(subtract(slice(p.earlier,128*b+s,2048),v[b],common)));
    vector<uint32_t> direction;
    for (Z a:v) direction.push_back(mod(a));
    Matrix digitRows, rawRows, combined{direction};
    array<P,8> x,e;
    P opening(11*p.e0.size());
    digits(opening,0,p.e0,8,11,256);
    int pivotCountAdded=0;
    for (int c=0; c<8; ++c) {
        int index=59*8+c;
        x[c]=slice(common,c,256);
        e[c]=slice(p.e0,index,256);
        vector<uint32_t> rawValues;
        for (int b=0; b<8; ++b) {
            auto image=raw(p,b,index);
            assert(zero(subtract(image,v[b],x[c])));
            rawValues.push_back(evaluate(image,37));
        }
        rawRows.push_back(rawValues);
        vector<uint32_t> reconstructed(8);
        Z weight=1;
        for (int l=0; l<11; ++l) {
            int piece=11*index+l;
            assert(piece/8>=649 && piece/8<660);
            vector<uint32_t> row;
            for (int b=0; b<8; ++b) {
                auto value=evaluate(block(p,b,piece),37);
                row.push_back(value);
                reconstructed[b]=mod(reconstructed[b]+Wide(weight)*value);
            }
            digitRows.push_back(row);
            auto trial=combined;
            trial.push_back(row);
            if (rankOf(trial,8)>int(combined.size())) {
                ++pivotCountAdded;
                combined.push_back(row);
            }
            weight=mult(weight,8);
        }
        assert(reconstructed==rawValues);
        assert(aggregate(opening,index,0)==e[c]);
    }
    assert(rankOf(rawRows,8)==1);
    assert(rankOf(digitRows,8)==expected && pivotCountAdded==expected-1);
    assert(rawDirection(x,e)==511);
    auto fixedPoint=p.coins.eq(0,5)[0];
    auto expectedOpening=Opening::scale(fixedPoint,270549121*v[3]);
    for (int j=0; j<256; ++j)
        assert(e[0][j]==(j%64==0 ? expectedOpening[j/64] : 0));
    auto vanishing=p.coins;
    vanishing.coords[0]=Opening::one;
    assert(zero(vanishing.rootPartials(p.input)));
    int openingSize=openingRank(p,256);
    int shortOpening=openingRank(p,192);
    int projected=256*pivotCountAdded;
    if (expected==3) {
        projected=tripleShifts(p,v);
        assert(projected==737 && openingSize>=256 && shortOpening>=192);
        cout << "three projected digit columns, shifts 256 256 225, exact rank " << projected << endl;
    }
    if (expected==4) assert(openingSize>=320 && shortOpening>=256);
    if (expected==5) assert(openingSize>=256 && shortOpening>=192);
    cout << "69 positions share one image, all 88 pieces recombine at the helper" << endl;
    cout << "evaluated raw rank 1, digit rank " << expected
         << ", new directions modulo the raw span " << pivotCountAdded << endl;
    cout << "raw opening-kernel rank 511, shifts before opening credit " << 511+projected << endl;
    cout << "full and short opening ranks " << openingSize << " " << shortOpening
         << ", total joint shifts " << 511+projected+openingSize << endl;
}
