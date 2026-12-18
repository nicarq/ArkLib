#pragma once
#include "model/law/prefix.hpp"

namespace Affine {
using Field::K;

K subtract(K a, const K& b) {
    for (int i=0;i<64;i++) a[i]=minusq(a[i],b[i]);
    return a;
}

K shift(const K& a) {
    K b;
    b[0]=mult(a[63],Field::root);
    for (int i=1;i<64;i++) b[i]=a[i-1];
    return b;
}

struct Pair {
    K even,odd;

    Pair operator-(const Pair& x) const {
        return {subtract(even,x.even),subtract(odd,x.odd)};
    }

    Pair operator*(const Pair& x) const {
        auto a=Field::times(even,x.even);
        auto b=Field::times(odd,x.odd);
        auto c=Field::times(subtract(even,odd),subtract(x.even,x.odd));
        for (int i=0;i<64;i++) c[i]=mod(a[i]+b[i]-c[i]);
        return {subtract(a,subtract(K{},shift(b))),c};
    }

    Pair inverse() const {
        auto v=Field::inverse(subtract(Field::times(even,even),shift(Field::times(odd,odd))));
        Pair r{Field::times(even,v),subtract(K{},Field::times(odd,v))};
        auto unit=(*this)*r;
        assert(Field::null(unit.odd) && unit.even[0]==1);
        unit.even[0]=0;
        assert(Field::null(unit.even));
        return r;
    }
};

Pair project(const P& x) {
    P ev(128),od(128);
    for (int i=0;i<128;i++) {
        ev[i]=x[2*i];
        od[i]=x[2*i+1];
    }
    return {Field::project(ev,0),Field::project(od,0)};
}

void check(const vector<P>& masks) {
    P common(256);
    vector<P> extra(2560,P(256));
    ifstream f("placement");
    for (int i=0;i<1024;i++) {
        P row(256),m(256);
        for (int j=4;j<16;j++) assert(f>>row[j]);
        for (int j=0;j<64;j++) m[4*j]=masks[i][j];
        P product=convolution(row,m);
        for (int j=0;j<256;j++) common[j]+=product[j];
        int diagonal,tail;
        assert(f>>diagonal>>tail);
        for (int c : {diagonal,tail}) {
            if (c==-1) continue;
            int lane=i%5%4;
            for (int j=0;j<64;j++) extra[c][4*j+lane]+=masks[i][j];
        }
    }
    Z peak=0;
    P slots(15360*256);
    for (int c=0;c<2560;c++) {
        P z=extra[c];
        for (int j=0;j<256;j++) {
            z[j]+=common[j];
            peak=max(peak,abs(z[j]));
        }
        digits(slots,6*c*256,z,8,6,256);
    }
    assert(peak<=28672);
    cout<<"Affine example, L0 maximum absolute coefficient "<<peak<<"\n";
    for (Z sign : {ii,q-ii}) for (int start : {18,132}) {
        Field::root=sign;
        vector<vector<Pair>> rows(60);
        for (int r=0;r<60;r++) {
            for (int j=0;j<60;j++)
                rows[r].push_back(project(slice(slots,256*r+start+2*j,256)));
            for (int p=0;p<r;p++) {
                Pair pivot=rows[r][p];
                for (int j=p;j<60;j++) rows[r][j]=rows[r][j]-pivot*rows[p][j];
                assert(Field::null(rows[r][p].even) && Field::null(rows[r][p].odd));
            }
            auto scale=rows[r][r].inverse();
            for (int j=r;j<60;j++) rows[r][j]=rows[r][j]*scale;
        }
        cout<<"Affine example, sign "<<sign<<", start "<<start<<", 60 leading minors pass\n";
    }
}
}
