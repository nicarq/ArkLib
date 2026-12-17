#include "../../moving/system.hpp"
int main(){
    Data d(loadTape("fixture"));
    auto& p=d.a.p;
    for(int i:d.a.active)for(int a=0;a<10;a++){
        int h=i*10+a;
        d.a.high.fresh[h]=true;
        put(d.a.raw,h,P(128));
    }
    digits(d.td,0,d.a.raw,16,8,128);
    d.fixed=d.a.assemble(d.a.raw,P(256));
    for(int g=0;g<8;g++){
        int extra=g==7?99:g==0?100:-1;
        Local s(d,g,0,false,{},3,extra);
        s.fixed.erase(remove(s.fixed.begin(),s.fixed.end(),9),s.fixed.end());
        bool yes=s.prepare();
        cout<<"pre "<<yes<<" ";
        s.report(0);
        cout<<"local:";
        for(int e:{1,2}){
            root=e==1?ii:q-ii;
            Basis z;
            for(int k:{0,1}){
                vector<K> v;
                for(int j:s.js)v.push_back(g*512+j<480&&(g*512+j)/240==k?project(p.E,(g*512+j)%240):K{});
                z.insert(v);
            }
            cout<<" d"<<z.rows.size()<<" omit";
            for(int b:d.a.active){
                vector<K> v;
                for(int j:s.js)v.push_back(project(p.S2,1024*b+512*(g%2)+j));
                if(!z.insert(v))cout<<" "<<b;
            }
            cout<<" count "<<z.rows.size();
        }
        cout<<" maps";
        for(const auto& a:s.maps)cout<<" "<<a.id<<"-"<<a.needed.size();
        cout<<endl;
    }
}
