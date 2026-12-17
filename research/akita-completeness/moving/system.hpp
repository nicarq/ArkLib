#pragma once
#include "correct.hpp"
#include "source.hpp"

struct Data {
    Layout a;
    P fixed,td;
    explicit Data(const P& tape):a(tape,true),fixed(a.assemble(a.raw,P(256))),td(2400*128){
        digits(td,0,a.raw,16,8,128);
        cout<<"active";for(int b:a.active)cout<<" "<<b;cout<<endl;
        for(Z e:{ii,q-ii}){
            root=e;
            P u(128);
            for(int j=0;j<128;j++)u[j]=a.p.mask(1,109)[16*j];
            Field::inverse(project(u,0));
        }
    }
};
int loc(int group,int b,int j){
    return b<12?b*512+j-3312:512*group+j-2400*(b-12);
}
struct Local {
    const Data& d;
    int g;
    int protect,extra;
    bool restore;
    int scalar=0,extras=0;
    vector<int> js,fixed,random;
    vector<Kernel::Map> maps;
    Basis plus,minus;
    set<int> reserve;
    int dim=0;
    bool fresh(int b,int j)const{return d.a.high.allowed(loc(g,b,j));}
    bool binary(int b,int j)const{return protect==2&&b==11&&j>=80&&j<144;}
    bool extraTouches(int b,int j)const{
        int i=loc(g,b,j);
        return (0<=i&&i<2400)&&(d.a.high.allowed(i)||!zero(slice(d.td,i,128)));
    }
    Local(const Data& data,int r,int anchor,bool retry,const set<pair<int,int>>& paid,int pair,int release=-1):d(data),g(r),protect(anchor),extra(release),restore(retry){
        for(int j:d.a.p.allowed(g,restore,extra)){
            if(protect==1&&(fslot(j)||fresh(11,j)))continue;
            if(protect==2&&208<=j&&j<240)continue;
            js.push_back(j);
        }
        for(int b=0;b<14;b++){
            if(b>=12){
                if(!(pair&(1<<(b-12)))||none_of(js.begin(),js.end(),[&](int j){return extraTouches(b,j);}))continue;
                extras|=1<<(b-12);
            }
            bool moving=(b>=6&&any_of(js.begin(),js.end(),[&](int j){return fresh(b,j);}))||
                (b==11&&any_of(js.begin(),js.end(),fslot));
            (moving?random:fixed).push_back(b);
        }
        array<int,14> qty{};
        for(int b:random)for(int j:js)qty[b]+=fresh(b,j);
        auto price=[&](int j){
            int cost=0;
            for(int b:random)if(fresh(b,j))cost+=100000/(qty[b]*qty[b]+1);
            return cost+(binary(11,j)?500:0);
        };
        stable_sort(js.begin(),js.end(),[&](int a,int b){return price(a)<price(b);});
        for(int a=0;a<=16;a++){
            if(a==16&&(extra<0||extra==109))continue;
            if(a>=8&&a<16&&!restore)continue;
            if((a<2&&g!=0)||(a==7&&g!=4&&g!=5&&extra<0))continue;
            Kernel::Map m(d.a.p,g,a,js,extra);
            m.remaining(paid);
            if(m.needed.empty())continue;
            scalar|=1<<a;
            dim+=m.needed.size();
            maps.push_back(std::move(m));
        }
    }
    bool baseRank(Z e,Basis& m){
        root=e;
        m=constraints(d.a.p,g,js);
        for(int b:fixed){
            vector<K> row;
            for(int j:js){
                int k=loc(g,b,j);
                if(b<12)row.push_back(project(d.fixed,b*512+j));
                else row.push_back(k>=0&&k<2400?project(d.td,k):K{});
            }
            if(!m.insert(row))return false;
        }
        reserve.insert(m.pivots.begin(),m.pivots.end());
        return true;
    }
    int slack() const {
        int gap=512;
        for(int set=1;set<1<<random.size();set++){
            array<int,2400> hits{};
            for(unsigned i=0;i<random.size();i++)if((set>>i)&1)
                for(int j:js)if(fresh(random[i],j))hits[loc(g,random[i],j)]++;
            int n=0;
            for(unsigned h=0;h<js.size();h++)if(!reserve.count(h)){
                int j=js[h];
                int worth=0;
                for(unsigned i=0;i<random.size();i++)if((set>>i)&1){
                    if(fresh(random[i],j)&&hits[loc(g,random[i],j)]==1){worth=4;break;}
                    if(binary(random[i],j))worth=1;
                }
                n+=worth;
            }
            gap=min(gap,n-32*__builtin_popcount(set));
        }
        return gap;
    }
    bool prepare(){
        if(js.empty()||js.size()<=unsigned((dim+127)/128+fixed.size()))return false;
        if(!baseRank(ii,plus)||!baseRank(q-ii,minus))return false;
        return slack()>=4;
    }
    vector<P> direction(int l)const{
        auto a=Kernel::single(plus,js.size(),l,ii),b=Kernel::single(minus,js.size(),l,q-ii);
        vector<P> w;
        for(unsigned i=0;i<js.size();i++)w.push_back(Kernel::crt(a[i],b[i]));
        return w;
    }
    int solve(P* delta=nullptr){
        Kernel::Elimination m(dim);
        vector<vector<P>> kernels;
        for(unsigned l=0;l<js.size()&&m.rank<dim;l++)if(!reserve.count(l)){
            auto w=direction(l);
            Rows out(128,Row(dim));
            int start=0;
            for(const auto& map:maps){
                map.appendImages(w,out,start);
                start+=map.needed.size();
            }
            int prev=m.rank;
            for(int k=0;k<128;k++)m.add(out[k],delta?128*int(kernels.size())+k:-1);
            if(delta)kernels.push_back(std::move(w));
            if(m.rank>prev)reserve.insert(l);
        }
        if(delta&&m.rank==dim){
            unsigned l=0;
            while(l<js.size()&&reserve.count(l))l++;
            if(l==js.size())return dim;
            auto w=direction(l);
            Rows out(128,Row(dim));
            int start=0;
            for(const auto& map:maps){map.appendImages(w,out,start);start+=map.needed.size();}
            for(auto& x:out[0])x=minusq(0,x);
            auto ans=m.solve(out[0],128*kernels.size());
            for(unsigned h=0;h<js.size();h++)put(*delta,512*g+js[h],w[h]);
            for(unsigned i=0;i<kernels.size();i++){
                auto coeff=slice(ans,i,128);
                for(unsigned h=0;h<js.size();h++)if(!zero(kernels[i][h])){
                    auto x=convolution(coeff,kernels[i][h]);
                    for(int k=0;k<128;k++){
                        auto& dest=delta->at((512*g+js[h])*128+k);
                        dest=center(dest+x[k]);
                    }
                }
            }
        }
        return m.rank;
    }
    void record(set<pair<int,int>>& paid)const{
        for(const auto& m:maps){
            cout<<"paid "<<m.id<<" "<<m.needed.front()<<" "<<m.needed.back()<<" "<<m.needed.size()<<endl;
            if(m.id!=16)for(int k:m.needed)paid.insert({m.id,k});
        }
    }
    void report(int rank)const{
        if(extra>=0)cout<<"released "<<extra<<endl;
        cout<<"group "<<g<<" protect "<<protect<<" outer "<<restore<<" width "<<js.size()<<" maps "<<scalar<<" pair "<<extras
            <<" fixed "<<fixed.size()<<" moving "<<random.size()<<" scalar "<<rank<<"/"<<dim
            <<" reserve "<<reserve.size()<<" margin "<<slack()<<endl;
    }
};
