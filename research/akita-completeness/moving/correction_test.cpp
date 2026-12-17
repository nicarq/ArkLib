#include "system.hpp"
void compare(int g,int index,bool protect,int extra){
    Data d(loadTape("fixture"));
    Local l(d,g,protect,index==12,{},0,extra);
    Kernel::Map m(d.a.p,g,index,l.js,extra);
    m.remaining({});
    assert(!m.needed.empty());
    auto& p=d.a.p;
    int stride=m.size;
    P coeff(256*2048);
    if(index==16){
        for(auto& [j,x]:p.S.at(extra))put(coeff,j,x);
    }else if(index==7)coeff=p.resp;
    else if(index==6)copy(p.open1.begin(),p.open1.end(),coeff.begin());
    else{
        assert(index==12);
        for(auto& [offset,data]:p.outer[4])if((offset+88)*256<=int(coeff.size()))
            copy(data.begin(),data.end(),coeff.begin()+offset*256);
    }
    mt19937_64 random(0xc85e);
    vector<P> v;
    for(unsigned i=0;i<l.js.size();i++){
        P x(128);
        for(auto& z:x)z=center(random()%q);
        v.push_back(x);
    }
    Rows found(128,Row(m.needed.size()));
    m.appendImages(v,found,0);
    for(int k:{0,1,63,127}){
        P delta(coeff.size());
        for(unsigned i=0;i<l.js.size();i++){
            P x(128);
            for(int j=0;j<128;j++)x[(j+k)%128]=(j+k<128?1:-1)*v[i][j];
            put(delta,512*g+l.js[i],x);
        }
        auto answer=formal(coeff,delta,stride);
        if(index==16)answer=reduced(answer);
        assert(!zero(answer));
        for(unsigned j=0;j<m.needed.size();j++)
            assert(found[k][j]==mod(answer[m.needed[j]]));
        for(unsigned i=0;i<answer.size();i++)if(!binary_search(m.needed.begin(),m.needed.end(),i))assert(answer[i]==0);
    }
    cout<<"matched "<<index<<" group "<<g<<" size "<<m.needed.size()<<endl;
}
int main(int argc,char** argv){
    assert(argc==2);
    if(string(argv[1])=="0"){
        compare(0,12,false,-1);
        compare(2,6,false,-1);
    }else{
        assert(string(argv[1])=="3");
        compare(5,16,true,74);
        compare(5,7,true,74);
    }
}
