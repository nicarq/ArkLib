#include "../consecutive/score.hpp"
#include "high.hpp"
int released(int g){return g==0?100:g==7?99:-1;}
vector<int> positions(const History& p,int g){
    auto js=p.allowed(g,false,released(g));
    if(g==0)js.erase(remove_if(js.begin(),js.end(),[](int j){return j<80||fslot(j);}),js.end());
    return js;
}

void choose(Data& d){
    auto& a=d.a;
    auto& p=a.p;
    for(auto [b,k,s]:p.input.entries)
        assert(800<=b&&b<=805&&k<9+(b<802)&&s==1);
    assert(p.input.entries.size()==56);
    assert(p.input.strict.lower_bound(256)==p.input.strict.lower_bound(640));
    a.high=Exposure{};
    for(int b=16;b<=22;b++)assert(zero(slice(p.S2,b,1024*128)));
    for(int row=0;row<10;row++){
        vector<int> js;
        if(row<4){
            for(int k=0;k<2;k++)for(int j:positions(p,2*row+k))js.push_back(512*k+j);
        }else for(int j=0;j<1024;j++)js.push_back(j);
        set<int> keep(a.active.begin(),a.active.end());
        for(Z e:{ii,q-ii}){
            root=e;
            Basis base;
            if(row==0)for(int k=0;k<2;k++){
                vector<K> v;
                for(int j:js)v.push_back(j/240==k?project(p.E,j%240):K{});
                base.insert(v);
            }
            vector<vector<K>> rows;
            for(int b:a.active){
                vector<K> v;
                for(int j:js)v.push_back(project(p.S2,b*1024+j));
                rows.push_back(std::move(v));
            }
            auto all=base;
            for(const auto& w:rows)all.insert(w);
            int count=all.rows.size()-base.rows.size();
            if(count<int(rows.size()))for(unsigned i=0;i<rows.size();i++){
                auto t=base;
                for(unsigned j=0;j<rows.size();j++)if(i!=j)t.insert(rows[j]);
                if(!t.insert(rows[i]))keep.erase(a.active[i]);
            }
            cout<<"row "<<row<<" root "<<e<<" columns "<<js.size()<<" dimension "<<count<<" keep "<<keep.size()<<endl;
        }
        cout<<"lost "<<row;
        for(int b:a.active){
            if(keep.count(b)){
                int u=b*10+row;
                a.high.total++;
                a.high.fresh[u]=true;
                put(a.raw,u,P(128));
            }else{
                assert(row<4);
                cout<<" "<<b;
            }
        }
        cout<<endl;
    }
    digits(d.td,0,a.raw,16,8,128);
    d.fixed=a.assemble(a.raw,P(256));
    assert(zero(slice(d.fixed,9,512*128)));
    cout<<"joint "<<a.high.total<<endl;
}
bool low(Data& d){
    int pair=3;
    set<std::pair<int,int>> paid;
    bool pass=true;
    for(int g:{6,2,1,3,5,4,0,7}){
        Local s(d,g,g==0,false,paid,pair,released(g));
        auto cols=s.js;
        sort(cols.begin(),cols.end());
        assert(cols==positions(d.a.p,g));
        assert(count(s.fixed.begin(),s.fixed.end(),9)==1);
        s.fixed.erase(find(s.fixed.begin(),s.fixed.end(),9));
        bool ready=s.prepare();
        int n=ready?s.solve():-1;
        s.report(n);
        if(n!=s.dim||s.slack()<4){pass=false;continue;}
        s.record(paid);
        pair&=~s.extras;
    }
    cout<<"remaining "<<pair<<" pass "<<pass<<endl;
    return pass&&!pair;
}
int main(){
    Data d(loadTape("fixture"));
    choose(d);
    for(int a:{5,6}){
        ofstream proof("witness"+to_string(a));
        if(!Aligned::Projection(d.a.p,d.a.active,a).certify(cout,&proof))return 2;
    }
    summary(d.a,"score.json");
    return low(d)?0:1;
}
