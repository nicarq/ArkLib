#include "../moving/system.hpp"
using Lift=vector<P>;

int main(){
    Data d(loadTape("fixture"));
    auto& p=d.a.p;
    auto& live=d.a.active;
    vector<int> js;
    for(int g:{2,3})for(int j:p.allowed(g,false))js.push_back(j+512*(g-2));
    stable_partition(js.begin(),js.end(),[](int j){return 128<=j&&j<192;});
    int n=js.size(),m=live.size();
    assert(n==880&&m==17);
    set<int> used;
    Basis plus,minus;
    auto compute=[&](Basis& base,Z e){
        root=e;
        for(int k=0;k<m;k++){
            vector<K> v(n+m);
            for(int i=0;i<n;i++)v[i]=project(p.S2,live[k]*1024+js[i]);
            v[n+k][0]=q-1;
            assert(base.insert(v));
        }
        for(int j:base.pivots){assert(j<n);used.insert(j);}
    };
    compute(plus,ii);
    compute(minus,q-ii);
    auto lift=[&](int col){
        auto u=Kernel::single(plus,n+m,col,ii);
        auto v=Kernel::single(minus,n+m,col,q-ii);
        Lift w;
        for(int j=0;j<n;j++)w.push_back(Kernel::crt(u[j],v[j]));
        return w;
    };
    ofstream file("witness1");
    auto write=[&](string tag,int target,const Lift& w){
        file<<tag<<" "<<target<<" "<<count_if(w.begin(),w.end(),[](auto& x){return !zero(x);})<<"\n";
        for(int i=0;i<n;i++)if(!zero(w[i])){
            file<<js[i];
            for(Z x:w[i])file<<" "<<x;
            file<<"\n";
        }
        assert(file);
    };
    Kernel::Map earlier(p,2,4,js);
    earlier.remaining({});
    assert(earlier.needed.size()==511);
    Kernel::Elimination basis(511);
    vector<Lift> nulls;
    for(int l=0;l<n&&basis.rank<511;l++)if(!used.count(l)&&!zero(earlier.w[l])){
        auto w=lift(l);
        Rows r(128,Row(511));
        earlier.appendImages(w,r,0);
        int prev=basis.rank;
        for(int k=0;k<128;k++)basis.add(r[k],128*nulls.size()+k);
        if(prev<basis.rank){
            write("kernel",js[l],w);
            nulls.push_back(std::move(w));
        }
    }
    assert(basis.rank==511);
    bool found=false;
    for(int b=0;b<m;b++){
        auto x=lift(n+b);
        write("right",live[b],x);
        Rows image(128,Row(511));
        earlier.appendImages(x,image,0);
        if(found||all_of(image[0].begin(),image[0].end(),[](Word v){return v==0;}))continue;
        for(auto& v:image[0])v=minusq(0,v);
        P coeff=basis.solve(image[0],128*nulls.size());
        for(unsigned u=0;u<nulls.size();u++)for(int i=0;i<n;i++)if(!zero(nulls[u][i])){
            auto z=convolution(slice(coeff,u,128),nulls[u][i]);
            for(int k=0;k<128;k++)x[i][k]=center(x[i][k]+z[k]);
        }
        write("corrected",live[b],x);
        cout<<"B1 slice 2 rank "<<basis.rank<<" corrected target "<<live[b]<<endl;
        found=true;
    }
    assert(found);
}
