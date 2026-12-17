#pragma once
#include "prefix.hpp"
using Field::Basis;
using Field::K;
using Field::project;
using Field::root;
vector<int> blocks(const Prefix& p){
    vector<int> b;
    for(int i=0;i<30;i++)if(!zero(slice(p.S2,i,1024*128)))b.push_back(i);
    return b;
}
void fixedResponse(Prefix& p){
    mt19937_64 rng(6815047);
    P z(128*1024);
    for(int b=0;b<30;b++)for(int k=0;k<31;k++){
        int sign=rng()%2?-1:1;
        for(int j=0;j<1024;j++)for(int l=0;l<128;l++)
            z[128*j+(k+l)%128]+=(k+l<128?sign:-sign)*p.S2[(1024*b+j)*128+l];
    }
    digits(p.Z,0,z,16,3,128);
    p.Z=pack(p.Z);
}
bool repeated(const Prefix& p){
    return slice(p.S2,1,1024*128)==slice(p.S2,4,1024*128);
}
bool randomSlot(int h){return h>=320 && h<640 && h%43!=0;}
void highImages(const Prefix& p,const vector<int>& active){
    vector<int> cols;
    for(int j=0;j<1024;j+=4){
        bool ok=true;
        for(int a=5;a<10;a++)if(!randomSlot(64*a+j/16))ok=false;
        if(ok)cols.push_back(j);
    }
    Basis b;
    for(int i:active){
        if(i==4 && repeated(p)) continue;
        vector<K> v;
        for(int j:cols)v.push_back(project(p.S2,1024*i+j));
        if(!b.insert(v))cout<<"missing A2 block "<<i<<endl;
    }
    cout<<"high "<<root<<" common="<<cols.size()<<" rank="<<b.rows.size()<<"/"<<active.size()-repeated(p)<<endl;
    assert(b.rows.size()==active.size()-repeated(p));
}
int image(int b,int j){
    int i=512*b+j-3312;
    return (i<0||i>=2400)?-1:i/8;
}
vector<int> taps(int r){
    vector<int> js;
    for(int h:freeSlots[r]){
        assert(h/32==r);
        for(int l=0;l<16;l++)js.push_back(h%32*16+l);
    }
    stable_partition(js.begin(),js.end(),[](int j){return j>=272;});
    return js;
}
Basis constraints(const Prefix& p,int r,const vector<int>& js){
    Basis b;
    for(int i=0;i<30;i++){
        vector<K> v;
        for(int j:js)v.push_back(project(p.S2,1024*i+r%2*512+j));
        b.insert(v);
    }
    for(int i=0;i<2;i++){
        vector<K> v;
        for(int j:js) {
            int s=r*512+j;
            v.push_back(s/240==i?project(p.E,s%240):K{});
        }
        b.insert(v);
    }
    return b;
}
bool append(Basis& b,const P& x,int row,const vector<int>& js){
    vector<K> v;
    for(int j:js)v.push_back(project(x,512*row+j));
    return b.insert(v);
}
int sourceDigit(int r,int i,int j){
    if(i==12) return 512*r+j-2400*(r==5);
    return 512*i+j-3312;
}
void certify(const Prefix& p,const vector<int>& liveBlocks,int r){
    auto js=taps(r);
    Basis b=constraints(p,r,js);
    int before=b.rows.size();
    for(int i=0;i<6;i++)if(!append(b,p.Z,i,js))cout<<"missing fixed "<<i<<" ";
    set<int> free(js.begin(),js.end());
    for(int s:b.pivots)free.erase(js[s]);
    cout<<"row "<<r<<" H="<<before<<" HZ="<<b.rows.size()<<" columns";
    set<int> used;
    vector<int> moving={11,6,10,7,8,9};
    if(r==0||r==5)moving.push_back(12);
    for(int i:moving){
        int take=-1;
        for(int j:free){
            int d=sourceDigit(r,i,j);
            if(d<0||d>=2400)continue;
            int hits=0;
            for(int l:moving)for(int col:js)hits+=sourceDigit(r,l,col)==d;
            if(hits!=1)continue;
            int t=d/8;
            if((t/10==1||t/10==4)&&repeated(p))continue;
            if(t>=0&&t%10>=5&&count(liveBlocks.begin(),liveBlocks.end(),t/10)&&!used.count(t)){
                used.insert(t);
                take=j;
                break;
            }
        }
        cout<<" "<<i<<"/"<<take<<"/"<<(take<0?-1:sourceDigit(r,i,take)/8);
        free.erase(take);
    }
    cout<<endl;
    assert(int(b.rows.size())==before+6 && used.size()==moving.size());
}
void rankTest(const Prefix& p){
    auto v=blocks(p);
    cout<<"active";
    for(int i:v)cout<<" "<<i;
    cout<<endl;
    for(Z e:{ii,q-ii}){
        root=e;
        assert(mult(e,e)==q-1);
        highImages(p,v);
        for(int r=0;r<8;r++)certify(p,v,r);
    }
}
