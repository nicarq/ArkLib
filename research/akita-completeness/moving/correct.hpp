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
struct Map {
    int size,extent,id;
    vector<int> needed;
    vector<P> w;
    Map(const History& p,int r,int a,const vector<int>& js,int extra=-1){
        id=a;
        size=(a==7||a==16)?2048:a>=2?256:128;
        extent=2*size-1;
        for(int j:js){
            int col=512*r+j;
            P v(2*size);
            int tap=col/(size/128);
            P t(size);
            if(a<2){
                auto& x=a==0?p.f0:p.f1;
                if(col<int(x.size()/128))t=slice(x,col,128);
            }else if(a<7){
                int b=a-2;
                if(b==4){if(tap<1760)t=slice(p.open1,tap,256);}
                else if(tap<(cuts[b+1]-cuts[b])*64)t=slice(p.td,cuts[b]*64+tap,256);
            }else if(a==16){
                assert(extra>=0&&extra<109);
                for(const auto& [h,data]:p.S[extra])if(tap==h)t=data;
            }else if(a>=8){
                for(const auto& [offset,data]:p.outer[a-8])if(tap>=offset&&tap<offset+88)t=slice(data,tap-offset,256);
            }else{
                assert(r==4||r==5||extra>=0);
                t=slice(p.resp,tap,2048);
            }
            copy(t.begin(),t.end(),v.begin()+128*(col%(size/128)));
            assert(all_of(v.begin()+extent-127,v.end(),[](Z z){return z==0;}));
            w.push_back(std::move(v));
        }
    }
    void remaining(const set<pair<int,int>>& paid){
        if(id==16){
            if(any_of(w.begin(),w.end(),[](const P& a){return !zero(a);}))
                for(int i=0;i<2048;i++)needed.push_back(i);
            return;
        }
        vector<bool> possible(extent,false);
        for(const auto& t:w){
            int first=-1,last=-1;
            for(int i=0;i<extent;i++)if(t[i]){
                if(first<0)first=i;
                last=i;
            }
            if(first>=0)fill(possible.begin()+first,possible.begin()+last+128,true);
        }
        for(int i=0;i<extent;i++)if(possible[i]&&!paid.count({id,i}))needed.push_back(i);
    }
    void appendImages(const vector<P>& v,Rows& out,int start)const{
        if(int(needed.size())==extent){full(v,out,start);return;}
        Rows wide(128,Row(extent));
        full(v,wide,0);
        if(id==16){
            for(int k=0;k<128;k++)for(int i=0;i<2048;i++)
                out[k][start+i]=i==2047?wide[k][i]:minusq(wide[k][i],wide[k][2048+i]);
            return;
        }
        for(int k=0;k<128;k++)for(unsigned i=0;i<needed.size();i++)
            out[k][start+i]=wide[k][needed[i]];
    }
    void full(const vector<P>& v,Rows& out,int start)const{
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
}
