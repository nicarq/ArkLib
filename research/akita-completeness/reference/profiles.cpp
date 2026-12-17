#include "assembly.hpp"

void appendSlots(History& p,int start,const P& value){
    assert(value.size()%2048==0);
    for(int j=0;j<int(value.size())/2048;j++){
        P x=slice(value,j,2048);
        if(!zero(x))p.S[(start+j)/256].emplace_back((start+j)%256,std::move(x));
    }
}

P groupedImage(const History& p,int r){
    map<P,P> groups;
    for(const auto& [j,x]:p.S[r]){
        auto& group=groups.try_emplace(x,2048,0).first->second;
        for(int k=0;k<2048;k++)group[k]+=p.setup[2048*j+k];
    }
    P total(4096);
    for(auto& [x,sum]:groups)accumulateProduct(total,x,sum);
    return reduced(total);
}

void repeatBlocks(History& p,const P& tape,int patterns){
    assert((patterns==1||patterns==2||patterns==8)&&tape.size()==2560*2048);
    for(auto& row:p.S)row.clear();
    p.e0.assign(1024*256,0);
    P col(5*2048);
    for(int h=0;h<512;h++)for(int j=0;j<5*2048;j++)col[j]+=tape[5*h*2048+j];
    auto packing=p.coins.eq(0,5);
    mt19937_64 rng(37081);
    vector<P> bs(8,P(512));
    P aq(4096),z(5*2048);
    for(int a=0;a<patterns;a++){
        P x(2048,1);
        if(patterns==2)for(auto& v:x)v=rng()%2?1:-1;
        if(patterns==8)for(auto& v:x)v=center(rng()%(q-1)+1);
        P digit(5*2048);
        digits(digit,0,x,128,5,2048);
        auto t=reduced(formal(col,digit,2048));
        P digitsT(2048*11),partial(256),maskSum(2048);
        digits(digitsT,0,t,8,11,256);
        for(int j=0;j<2048;j++){
            auto term=Opening::scale(packing[j%32],x[j]);
            for(int d=0;d<4;d++){
                auto& y=partial[d*64+j/32];
                y=center(y+term[d]);
            }
        }
        for(int b=a;b<1024;b+=patterns){
            put(p.e0,b,partial);
            auto mask=p.mask(0,b);
            for(int j=0;j<2048;j++)maskSum[j]+=mask[j];
            appendSlots(p,16768+11*b,digitsT);
        }
        for(int b=a;b<128;b+=patterns)for(int j=0;j<88;j++)
            accumulateProduct(bs[0],slice(tape,88*b+j,256),slice(digitsT,j,256));
        for(int d=0;d<5;d++){
            auto v=convolution(maskSum,slice(digit,d,2048));
            for(int j=0;j<2048;j++)z[2048*d+j]+=v[j];
        }
        accumulateProduct(aq,maskSum,t);
    }
    for(int d=0;d<5;d++)
        accumulateProduct(aq,slice(z,d,2048),slice(col,d,2048),-1);
    assert(zero(reduced(aq)));
    for(int i=1;i<8;i++)bs[i]=bs[0];
    P response(30*2048);
    digits(response,0,z,8,6,2048);
    for(int h=0;h<512;h++)appendSlots(p,30*h,response);
    P opening(11*p.e0.size());
    digits(opening,0,p.e0,8,11,256);
    appendSlots(p,15360,opening);
    p.d0=formal(tape,opening,256);
    p.q0=p.consistency(0,p.e0);
    p.out0.assign(67*2048,0);
    digits(p.out0,0,p.q0,8,11,256);
    int pos=256*11;
    quotient(p.out0,pos,aq,11);
    for(auto& v:bs)quotient(p.out0,pos,v,11);
    quotient(p.out0,pos,p.d0,11);
    assert(pos==50688);
    p.f0=p.chain(p.out0,pos,bs,p.d0,11);
    assert(pos==57546368-28032*2048);
    appendSlots(p,28032,p.out0);
    for(int r=0;r<110;r++)put(p.T,r,groupedImage(p,r));
    for(int r:{0,60,66,109}){
        P plain(4096);
        for(const auto& [j,x]:p.S[r])accumulateProduct(plain,x,slice(p.setup,j,2048));
        assert(slice(p.T,r,2048)==reduced(plain));
    }
    digits(p.td,0,p.T,16,8,256);
    p.resp.assign(256*2048,0);
    p.S2.assign(30*1024*128,0);
    p.secondLevel();
}

set<int> loadSet(const string& path){
    ifstream f(path);
    int v;
    set<int> output;
    while(f>>v)output.insert(v);
    assert(f.eof()&&!output.empty());
    return output;
}

void independentRows(const History& p,const string& name){
    ofstream out(name+".rank");
    ofstream minors(name+".minors",ios::binary);
    for(Z s:{ii,q-ii}){
        root=s;
        Basis m;
        for(int i=0;i<1024&&m.rows.size()<30;i++){
            int j=(i*37)%1024;
            vector<K> v;
            for(int b=0;b<30;b++)v.push_back(project(p.S2,1024*b+j));
            if(m.insert(v)){
                out<<j<<" ";
                for(int b=0;b<30;b++)for(auto v:slice(p.S2,1024*b+j,128)){
                    assert(abs(v)<=16);
                    minors.put(char(int8_t(v)));
                }
            }
        }
        assert(m.rows.size()==30);
        out<<"\n";
        cout<<name<<" projected rank "<<m.rows.size()<<endl;
    }
    assert(out.good()&&minors.good()&&minors.tellp()==2*30*30*128);
}

void certify(const History& p,const string& name){
    bool full=name=="constant"||name=="alternating"||name=="field";
    bool scatter=name.find("scatter")==0;
    set<int> used=full?set<int>{}:scatter?p.input.occupied:loadSet("before");
    for(int h=0;h<(full?256:32);h++)used.insert(h);
    for(int s=0;s<4;s++)for(int r=cuts[s];r<cuts[s+1];r++)if(!p.S[r].empty()){
        for(const auto& col:p.S[r])used.insert(col.first);
        for(int t=0;t<8;t++)used.insert(8*(r-cuts[s])+t);
        for(int t=0;t<2;t++)used.insert(2*r+t);
    }
    if(full){
        assert(*used.rbegin()<256);
        independentRows(p,name);
    }
    if(!scatter&&!full){
        auto cap=loadSet("after");
        assert(includes(cap.begin(),cap.end(),used.begin(),used.end()));
    }
    ofstream out(name+".free");
    for(int b=0;b<30;b++){
        vector<int> nonzero;
        for(int j=0;j<1024;j++){
            auto x=slice(p.S2,1024*b+j,128);
            for(auto v:x)assert(abs(v)<=16);
            if(!zero(x))nonzero.push_back(j);
        }
        for(int a=0;a<10;a++)for(int j:nonzero)if(!used.count(64*a+j/16)){
            out<<b<<" "<<a<<" "<<j<<"\n";
            break;
        }
    }
    assert(out.good());
}

void writeWitness(const History& p,const string& name,bool original=true){
    if(original)certify(p,name);
    P t(300*128);
    for(int b=0;b<30;b++){
        auto x=slice(p.S2,b,1024*128);
        if(!zero(x))put(t,b,linear(p.setup,x,1024,10));
    }
    P tail(3072*128);
    copy(p.E.begin(),p.E.end(),tail.begin());
    digits(tail,240*128,t,16,8,128);
    auto y=linear(p.setup,P(tail.begin()+240*128,tail.begin()+2640*128),2400,2);
    auto d=linear(p.setup,p.E,240,2);
    int k=2640*128;
    auto f=bits(y),h=bits(d);
    store(tail,k,f);
    store(tail,k,h);
    store(tail,k,bits(reduced(formal(p.setup,f,128))));
    store(tail,k,bits(reduced(formal(p.setup,h,128))));
    assert(k+3072*128==755712);
    auto v=pack(tail);
    for(int j=0;j<3072;j++){
        Z logical=0,physical=0;
        for(int l=0;l<128;l++){
            auto x=tail[128*j+l],z=v[128*j+l];
            if(j>=2640)assert(x==0||x==-1);
            logical+=(l%4==0?1:2)*x*x;
            physical+=z*z;
        }
        assert(logical==physical);
        if(j>=2640)assert(physical<=224);
    }
    ofstream output(name+".bin",ios::binary);
    for(const P* vec:array<const P*,2>{&p.Z,&v}){
        for(auto z:*vec){
            assert(abs(z)<=16);
            output.put(char(int8_t(z)));
        }
    }
    assert(output.good()&&output.tellp()==12*512*128);
    cout<<name<<" active "<<blocks(p).size()<<endl;
}

P shifted(const P& tape){
    auto result=tape;
    mt19937_64 rng(7642);
    for(int h=256;h<640;h++)for(int i=0;i<2048;i++){
        Z delta=1+rng()%(q-1);
        int k=2048*h+i;
        result[k]=center(result[k]+delta);
        result[k+440*2048]=center(result[k+440*2048]-delta);
    }
    return result;
}

int main(int argc,char** argv){
    P tape=loadTape("fixture");
    History base(tape);
    if(argc==2){
        string name=argv[1];
        assert(name=="scatter6"||name=="scatter56");
        writeWitness(base,name);
        return 0;
    }
    writeWitness(base,"signed");
    for(auto [mode,name]:vector<pair<Input,string>>{
        {Input::Dense,"dense"},{Input::Single,"single"},
        {Input::Left,"left"},{Input::Right,"right"},{Input::Signed,"zero"}}){
        History p=base;
        if(mode==Input::Signed)p.coins.coords[0]=Opening::one;
        assemble(p,tape,mode);
        writeWitness(p,name);
    }
    auto changed=shifted(tape);
    for(int k:{1,2,8}){
        History p=base;
        repeatBlocks(p,tape,k);
        string name=k==1?"constant":k==2?"alternating":"field";
        writeWitness(p,name);
        History other=base;
        copy_n(changed.begin(),other.setup.size(),other.setup.begin());
        repeatBlocks(other,changed,k);
        assert(p.S==other.S&&p.T==other.T&&p.d0==other.d0&&p.d1==other.d1);
        assert(p.S2==other.S2&&p.Z==other.Z&&p.E==other.E);
        writeWitness(other,name+"-shift",false);
    }
}
