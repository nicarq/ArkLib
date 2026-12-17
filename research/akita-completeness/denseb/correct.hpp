#pragma once
#include "history.hpp"
using Word=uint32_t;
using Row=vector<Word>;
using Rows=vector<Row>;
using Count=array<int,6>;
namespace Kernel {
vector<K> single(const Basis& m,int n,int col,Z component){
    root=component;
    vector<K> v(n);
    v[col][0]=1;
    for(int l=int(m.rows.size())-1;l>=0;l--){
        int j=m.pivots[l];
        for(int i=j+1;i<n;i++)if(!Field::null(v[i])&&!Field::null(m.rows[l][i])){
            auto t=Field::times(m.rows[l][i],v[i]);
            for(int k=0;k<64;k++)v[j][k]=minusq(v[j][k],t[k]);
        }
    }
    assert(v[col][0]==1);
    for(const auto& row:m.rows){
        K check{};
        for(int i=0;i<n;i++)if(!Field::null(v[i])&&!Field::null(row[i])){
            auto t=Field::times(row[i],v[i]);
            for(int k=0;k<64;k++)check[k]=mod(check[k]+t[k]);
        }
        assert(Field::null(check));
    }
    return v;
}
P crt(const K& a,const K& b){
    static const Z half=inv(2),h=inv(mod(2*ii));
    P x(128);
    for(int k=0;k<64;k++){
        x[k]=center(Wide(a[k]+b[k])*half);
        x[64+k]=center(Wide(a[k]-b[k])*h);
    }
    return x;
}
Basis fixed(const History& p,int r,const vector<int>& js,Z e){
    root=e;
    auto m=constraints(p,r,js);
    for(int b=0;b<6;b++)assert(append(m,p.Z,b,js));
    return m;
}
struct Map {
    int size,extent;
    vector<P> w;
    Map(const History& p,int r,int a,const vector<int>& js){
        size=r==5?2048:r==6?256:128;
        extent=2*size-1-(r==5&&p.mode<2?512:0);
        for(int j:js){
            int col=512*r+j;
            P v(2*size);
            int tap=col/(size/128);
            P t(size);
            if(r==0){
                auto& x=a==0?p.f0:p.f1;
                if(col<int(x.size()/128))t=slice(x,col,128);
            }else if(r==6){
                if(tap<(cuts[a+1]-cuts[a])*64)t=slice(p.td,cuts[a]*64+tap,256);
            }else{
                assert(r==5);
                assert(160<=tap&&tap<=180);
                t=slice(p.out0,tap-128,2048);
                assert(all_of(t.begin()+1536,t.end(),[](Z z){return z==0;}));
                if(p.mode==2)t=slice(p.resp,tap,2048);
            }
            copy(t.begin(),t.end(),v.begin()+128*(col%(size/128)));
            assert(all_of(v.begin()+extent-127,v.end(),[](Z z){return z==0;}));
            w.push_back(std::move(v));
        }
    }
    void appendImages(const vector<P>& v,Rows& out,int start)const{
        int n=extent;
        vector<Wide> tmp(n+1);
        vector<int> nonzero;
        for(int j=0;j<int(w.size());j++){
            if(zero(v[j])||zero(w[j]))continue;
            nonzero.push_back(j);
            for(int k=0;k<128;k++)if(v[j][k]){
                for(int i=0;i<=n-128;i++)tmp[i+k]+=Wide(v[j][k])*w[j][i];
            }
        }
        for(int i=0;i<n;i++)out[0][i+start]=mod(tmp[i]);
        for(int k=1;k<128;k++){
            fill(tmp.begin(),tmp.end(),0);
            for(int j:nonzero)if(v[j][128-k]){
                auto a=v[j][128-k];
                for(int i=0;i<=n-128;i++)tmp[i]+=Wide(a)*w[j][i];
            }
            for(int i=0;i<n;i++){
                Z prev=i?out[k-1][i+start-1]:0;
                out[k][i+start]=mod(prev-tmp[i]-(i>=128?tmp[i-128]:0));
            }
            assert(mod(out[k-1][n+start-1]-tmp[n-128])==0);
        }
    }
};
inline Word addProduct(Word x,Word a,Word b){
    U y=U(a)*b+x;
    U t=(y>>32)*99+Word(y);
    U z=(t>>32)*99+Word(t);
    return z>=q?z-q:z;
}
void combineRows(Word* __restrict x,const Word* __restrict y,Word c,int size){
    for(int j=0;j<size;j++)x[j]=addProduct(x[j],c,y[j]);
}
struct Elimination{
    int rank=0;
    struct Step { int column,index; Word scale; Row prior; };
    vector<Step> steps;
    Rows pivots;
    explicit Elimination(int n):pivots(n){}
    void add(Row& x,int index){
        Row prior;
        if(index>=0)prior.resize(pivots.size());
        int size=pivots.size();
        for(int i=0;i<size;i++){
            if(x[i]==0)continue;
            if(pivots[i].empty()){
                Word z=inv(x[i]);
                for(int k=i;k<size;k++)x[k]=mult(x[k],z);
                if(index>=0)steps.push_back({i,index,z,std::move(prior)});
                pivots[i].swap(x);rank++;
                return;
            }
            if(index>=0)prior[i]=q-x[i];
            combineRows(x.data()+i,pivots[i].data()+i,q-x[i],size-i);
            assert(x[i]==0);
        }
    }
    P solve(Row target,int n)const{
        Row weights(target.size());
        P result(n);
        assert(steps.size()==target.size());
        for(int j=0;j<rank;j++){
            weights[j]=target[j];
            if(target[j])combineRows(target.data()+j,pivots[j].data()+j,q-target[j],rank-j);
            assert(target[j]==0);
        }
        for(auto it=steps.rbegin();it!=steps.rend();++it){
            Word a=mult(weights[it->column],it->scale);
            result.at(it->index)=center(a);
            combineRows(weights.data(),it->prior.data(),a,it->column);
        }
        return result;
    }
};
int price(const vector<int>& active,int r,int j){
    int value=0;
    for(int b=6;b<12;b++)if(eligible(active,b,j))value+=b==11?100:b==8?(r==5?80:12):b==6?40:b==7?5:6;
    return value;
}
struct Certificate{
    vector<int> js,targets,reserved;
    int rank=0,dim=0;
    Count counts{};
};
Certificate certify(const History& p,int r,const vector<int>& active,P* delta=nullptr){
    assert(r==0||r==5||r==6);
    Certificate cert;
    auto& js=cert.js;
    js=p.allowed(r,true);
    stable_sort(js.begin(),js.end(),[&](int a,int b){
        return price(active,r,a)<price(active,r,b);
    });
    auto plus=fixed(p,r,js,ii),minus=fixed(p,r,js,q-ii);
    set<int> taken(plus.pivots.begin(),plus.pivots.end());
    taken.insert(minus.pivots.begin(),minus.pivots.end());
    cout<<"group "<<r<<" slots "<<js.size()<<" pivots "<<plus.pivots.size()<<"/"<<minus.pivots.size()<<" union "<<taken.size()<<endl;
    vector<Map> maps;
    int n=0;
    for(int a=0;a<(r==6?4:r==0?2:1);a++){
        maps.emplace_back(p,r,a,js);
        n+=maps.back().extent;
    }
    Elimination m(n);
    vector<vector<P>> kernels;
    for(int l=0;l<int(js.size())&&m.rank<n;l++)if(!taken.count(l)){
        auto u=single(plus,js.size(),l,ii),v=single(minus,js.size(),l,q-ii);
        vector<P> w;
        for(int i=0;i<int(js.size());i++)w.push_back(crt(u[i],v[i]));
        Rows out(128,Row(n));
        int start=0;
        for(const auto& map:maps){
            map.appendImages(w,out,start);
            start+=map.extent;
        }
        int prev=m.rank;
        for(int k=0;k<128;k++)m.add(out[k],delta?128*int(kernels.size())+k:-1);
        if(delta)kernels.push_back(std::move(w));
        if(m.rank>prev)taken.insert(l);
    }
    for(int j=0;j<int(js.size());j++){
        if(taken.count(j))cert.reserved.push_back(js[j]);
        else {
            cert.targets.push_back(js[j]);
            for(int b=6;b<12;b++)if(eligible(active,b,js[j]))cert.counts[b-6]++;
        }
    }
    if(delta){
        int l=find(js.begin(),js.end(),cert.targets.at(0))-js.begin();
        auto u=single(plus,js.size(),l,ii),v=single(minus,js.size(),l,q-ii);
        for(int h=0;h<int(js.size());h++)put(*delta,r*512+js[h],crt(u[h],v[h]));
        Row target(n);
        int index=0;
        for(int a=0;a<int(maps.size());a++){
            P z;
            if(r==0)z=formal(*delta,a==0?p.f0:p.f1,128);
            if(r==5)z=formal(*delta,p.resp,2048);
            if(r==6){
                int start=cuts[a]*16384,end=cuts[a+1]*16384;
                z=formal(*delta,P(p.td.begin()+start,p.td.begin()+end),256);
            }
            for(int k=0;k<maps[a].extent;k++)target.at(index++)=mod(-z[k]);
        }
        assert(p.mode==2 && n==index);
        auto ans=m.solve(target,128*kernels.size());
        for(int i=0;i<int(kernels.size());i++){
            auto coeff=slice(ans,i,128);
            for(int h=0;h<int(js.size());h++)if(!zero(kernels[i][h])){
                auto x=convolution(coeff,kernels[i][h]);
                auto k0=128*(r*512+js[h]);
                for(int k=0;k<128;k++)(*delta)[k0+k]=center((*delta)[k0+k]+x[k]);
            }
        }
    }
    cert.rank=m.rank;cert.dim=n;
    cout<<"formal "<<m.rank<<"/"<<n<<" reserved "<<taken.size()<<" fresh";
    for(int v:cert.counts)cout<<" "<<v;
    cout<<endl;
    return cert;
}
}
