#include "rows.hpp"

using Matrix = array<array<P,5>,5>;

P timesBig(const P& a,const P& b) {
    assert(a.size()==1024 && b.size()==1024);
    array<Wide,2048> t{};
    for(int i=0;i<1024;i++) if(a[i])
        for(int j=0;j<1024;j++) t[i+j]+=Wide(a[i])*b[j];
    P z(1024);
    for(int i=0;i<1024;i++) z[i]=mod(t[i]+Wide(Field::root)*t[i+1024]);
    return z;
}

P determinant(const Matrix& a) {
    array<P,32> dp;
    for(auto& v:dp) v.resize(1024);
    dp[0][0]=1;
    for(int mask=0;mask<31;mask++) {
        int row=__builtin_popcount(mask);
        for(int i=0;i<5;i++) if(!(mask>>i&1)) {
            int sign=__builtin_popcount(mask>>(i+1))%2?-1:1;
            P y=timesBig(dp[mask],a[row][i]);
            addScaled(dp[mask|1<<i],y,sign);
        }
    }
    for(auto& v:dp[31]) v=mod(v);
    return dp[31];
}

P opening(const Input& m) {
    P slots(5*256*2048);
    for(int b=0;b<931;b++) {
        P v=unit(b),raw(256),d(256*11);
        for(int j=0;j<5;j++) {
            P entry=v;
            for(auto [i,a]:m.rows[b]) if(m.tags[m.address(j)]==i)
                addScaled(entry,rotateBy(v,1),a);
            for(int a=0;a<64;a++) {
                assert(entry[2*a]==v[2*a]);
                raw[a]+=entry[2*a]*(Z(1)<<(7*j));
            }
        }
        digits(d,0,raw,8,11,256);
        int start=b*11*256;
        copy_n(d.begin(),min<int>(d.size(),int(slots.size())-start),slots.begin()+start);
    }
    return slots;
}

P projectBig(const P& slots,int j) {
    P z(1024);
    for(int i=0;i<1024;i++)
        z[i]=mod(slots[2048*j+i]+Wide(Field::root)*slots[2048*j+i+1024]);
    return z;
}

void checkMinor(const P& early,const P& slots,int start) {
    Field::Basis e;
    for(int i=0;i<24;i++) {
        vector<Field::K> row;
        for(int j=0;j<24;j++) row.push_back(Field::project(early,256*i+start+2*j));
        for(int j=53;j<58;j++) row.push_back(Field::project(early,256*i+j));
        assert(e.insert(row) && e.pivots.back()==i);
    }
    for(int i=23;i>=0;i--) for(int k=i+1;k<24;k++) for(int j=24;j<29;j++) {
        auto t=Field::times(e.rows[i][k],e.rows[k][j]);
        for(int l=0;l<64;l++) e.rows[i][j][l]=minusq(e.rows[i][j][l],t[l]);
    }
    Matrix o;
    for(int a=0;a<5;a++) for(int j=0;j<5;j++) o[a][j]=projectBig(slots,256*a+53+j);
    auto opened=determinant(o);
    assert(opened[139]==mult(Field::root,251));
    for(int i=0;i<24;i++) for(int j=0;j<5;j++) {
        P coef(1024);
        for(int l=0;l<64;l++) coef[16*l]=e.rows[i][24+j][l];
        for(int a=0;a<5;a++)
            addScaled(o[a][j],timesBig(projectBig(slots,256*a+start+2*i),coef),-1);
    }
    assert(!zero(determinant(o)));
}

int main() {
    Input m;
    assert(m.period==1024 && m.marker==-1);
    auto early=assemble(responses(m)),slots=opening(m);
    for(int r=0;r<60;r++) {
        int mapped=3*m.blocks[r/3]+r%3;
        assert(mapped<24 && slice(early,r,256*128)==slice(early,mapped,256*128));
    }
    for(Z sign:{ii,q-ii}) {
        Field::root=sign;
        for(int start:{72,132}) checkMinor(early,slots,start);
        for(int start:{11,38}) {
            Field::Basis b;
            for(int i=start;i<start+16;i++) {
                vector<Field::K> row;
                for(int j=32;j<256;j++) row.push_back(Field::project(early,256*i+j));
                b.insert(std::move(row));
            }
            assert(b.rows.size()==13);
        }
    }
    cout<<"Both signs, old ranks 13 and 13, early rank 24, augmented rank 29 on both squares\n";
}
