#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
#include <iostream>
#include <fstream>
#include <string>
#include <numeric>
#include <utility>
#include <random>
#include <set>
using namespace std;
using Z = int64_t;
using U = uint64_t;
using Wide = __int128_t;
using P = vector<Z>;
constexpr Z q = 4294967197, ii = 983270775;
Z mod(Wide x) {
    Z r = x % q;
    return r < 0 ? r+q : r;
}
Z center(Wide x) {
    Z r=mod(x);
    return r>q/2?r-q:r;
}
Z mult(Z a,Z b) { return (U(a)*U(b))%U(q); }
Z minusq(Z a,Z b) { return a>=b?a-b:a+q-b; }
Z inv(Z a) {
    assert(a!=0);
    Z x=1;
    for(Z i=q-2;i;i/=2) {
        if(i&1)x=mult(x,a);
        a=mult(a,a);
    }
    return x;
}
P slice(const P& a,int j,int d) {
    assert(j>=0 && (j+1)*d<=int(a.size()));
    return P(a.begin()+j*d,a.begin()+(j+1)*d);
}
void put(P& a,int j,const P& b) {
    assert((j+1)*b.size()<=a.size());
    copy(b.begin(),b.end(),a.begin()+j*b.size());
}
void accumulateProduct(P& dst,const P& x,const P& y,int sign=1) {
    int n=x.size();
    assert(y.size()==x.size() && dst.size()==2*x.size());
    vector<Wide> tmp(2*n);
    for(int i=0;i<n;++i)if(x[i]) {
        Wide v=sign*x[i];
        for(int j=0;j<n;++j)tmp[i+j]+=v*y[j];
    }
    for(int i=0;i<2*n;++i)dst[i]=center(dst[i]+tmp[i]);
}
P reduced(const P& p) {
    int n=p.size()/2;
    P z(n);
    for(int i=0;i<n;++i)z[i]=center(p[i]-p[n+i]);
    return z;
}
bool zero(const P& p){return all_of(p.begin(),p.end(),[](Z x){return x==0;});}

namespace Field {
Z root;
using K=array<Z,64>;
bool null(const K& x) {return all_of(x.begin(),x.end(),[](Z z){return z==0;});}
K project(const P& p,int j) {
    assert((j+1)*128<=int(p.size()));
    K r;
    for(int k=0;k<64;k++) r[k]=mod(p[j*128+k]+Wide(root)*p[j*128+k+64]);
    return r;
}
K times(const K& a,const K& b) {
    __uint128_t c[128]={};
    for(int i=0;i<64;i++)if(a[i])
        for(int j=0;j<64;j++) c[i+j]+=U(a[i])*U(b[j]);
    K z;
    for(int i=0;i<64;i++) z[i]=mod(Wide(c[i])+Wide(root)*Wide(c[i+64]));
    return z;
}
K inverse(const K& a) {
    K result{};
    result[0]=1;
    K b=a;
    for(int step=1;step<64;step*=2) {
        K c=b;
        for(int i=step;i<64;i+=2*step) c[i]=minusq(0,c[i]);
        result=times(result,c);
        b=times(b,c);
    }
    Z v=inv(b[0]);
    for(Z& t:result)t=mult(t,v);
    K one{};
    one[0]=1;
    assert(times(result,a)==one);
    return result;
}
struct Basis {
    vector<vector<K>> rows;
    vector<int> pivots;
    bool insert(vector<K> row) {
        for(int i=0;i<int(rows.size());++i) {
            K x=row[pivots[i]];
            if(null(x))continue;
            for(int j=pivots[i];j<int(row.size());j++)if(!null(rows[i][j])){
                K t=times(rows[i][j],x);
                for(int k=0;k<64;k++)row[j][k]=minusq(row[j][k],t[k]);
            }
        }
        int j=0;
        while(j<int(row.size()) && null(row[j])) ++j;
        if(j==int(row.size()))return false;
        K v=inverse(row[j]);
        for(int k=j;k<int(row.size());k++)if(!null(row[k]))row[k]=times(row[k],v);
        pivots.push_back(j);
        rows.push_back(std::move(row));
        return true;
    }
};
}
