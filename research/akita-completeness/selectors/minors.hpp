#pragma once
#include "correct.hpp"
int address(int r,int b,int j){
    if(b<12)return 512*b+j-3312;
    assert(r==1||r==7);
    return 512*r+j-(r==7?2400:0);
}
void minor(const History& p,int r,const vector<int>& active){
    auto js=p.allowed(r,false);
    stable_partition(js.begin(),js.end(),[](int j){return j>=272;});
    for(Z e:{ii,q-ii}){
        auto m=Kernel::fixed(p,r,js,e);
        set<int> unused(js.begin(),js.end());
        for(int v:m.pivots)unused.erase(js[v]);
        vector<int> moving={11,6,8,10,7,9};
        if(r==1||r==7)moving.push_back(12);
        set<int> used;
        cout<<"minor "<<r<<" root "<<e<<" fixed "<<m.rows.size();
        for(int b:moving){
            int chosen=-1;
            for(int j:unused){
                int d=address(r,b,j);
                if(d<0||d>=2400||used.count(d/8)||!eligible(active,6+(240+d)/512,(240+d)%512))continue;
                int visits=0;
                for(int h:moving)for(int l:js)visits+=address(r,h,l)==d;
                if(visits!=1)continue;
                chosen=j;
                used.insert(d/8);
                break;
            }
            cout<<" "<<b<<"/"<<chosen<<"/"<<address(r,b,chosen);
            unused.erase(chosen);
        }
        cout<<endl;
        assert(used.size()==moving.size());
    }
}
void capacities(const History& p,const Kernel::Certificate& c,const vector<int>& active,int r){
    assert(c.dim==c.rank);
    auto a=c.counts;
    sort(a.begin(),a.end());
    for(int i=0;i<6;i++)assert(a[i]>=8*(i+1)+1);
    auto js=c.reserved;
    for(auto e:{ii,q-ii})Kernel::fixed(p,r,js,e);
    for(int b=6;b<12;b++)for(int j:c.targets)if(eligible(active,b,j)){
        int d=address(r,b,j);
        int n=0;
        for(int k=6;k<12;k++)for(int h:c.js)n+=address(r,k,h)==d;
        assert(n==1);
    }
    cout<<"reserve "<<r;
    for(int j:c.reserved)cout<<" "<<j;
    cout<<endl;
}
