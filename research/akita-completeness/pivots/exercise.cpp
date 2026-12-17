#include "../moving/source.hpp"
#include <map>

struct Window {
    int output, source;
    vector<int> columns;
};

vector<Window> loadWindows(){
    ifstream f("windows");
    string line;
    vector<Window> result;
    while(getline(f,line)){
        istringstream row(line);
        Window w;
        row >> w.output >> w.source;
        int h;
        while(row >> h)for(int j=0;j<16;j++)w.columns.push_back(16*h+j);
        assert(row.eof()&&!w.columns.empty());
        result.push_back(w);
    }
    assert(result.size()==37);
    return result;
}

enum class Input { Signed, Dense, Single, Left, Right };

void assemble(History& p,const P& tape,Input mode){
    const int n=2048;
    vector<P> source(6,P(6*n));
    if(mode==Input::Single)source[3][0]=1;
    else if(mode==Input::Left)source[2][3*n+17]=509;
    else if(mode==Input::Right)source[5][1]=1;
    else if(mode==Input::Dense){
        mt19937_64 rng(71693);
        for(auto& block:source)for(auto& x:block)x=center(rng()%q);
    }else{
        for(auto [b,k,s]:p.input.entries)
            source[b-800][(k/5)*n]+=s*(Z(1)<<(7*(k%5)));
    }
    P z(30*n),aq(2*n);
    vector<P> bs(8,P(512));
    p.e0.assign(1024*256,0);
    auto weights=p.coins.eq(11,9), low=p.coins.eq(0,5);
    for(auto& row:p.S)row.clear();
    auto append=[&](int offset,const P& v){
        for(int i=0;i<int(v.size())/n;i++){
            auto x=slice(v,i,n);
            if(!zero(x))p.S[(offset+i)/256].emplace_back((offset+i)%256,x);
        }
    };
    for(int b=800;b<=805;b++){
        const P& raw=source[b-800];
        for(int h=0;h<6;h++)for(int t=0;t<32;t++){
            auto w=Opening::mul(weights[h],low[t]);
            for(int j=0;j<64;j++){
                auto x=Opening::scale(w,raw[h*n+j*32+t]);
                for(int i=0;i<4;i++){
                    auto& y=p.e0[b*256+64*i+j];
                    y=center(y+x[i]);
                }
            }
        }
        P x(30*n);
        digits(x,0,raw,128,5,n);
        auto c=p.mask(0,b);
        for(int k=0;k<30;k++){
            auto v=convolution(c,slice(x,k,n));
            for(int j=0;j<n;j++)z[k*n+j]+=v[j];
        }
        auto img=reduced(formal(p.setup,x,n));
        put(p.earlier,b-800,img);
        accumulateProduct(aq,c,img);
        P y(11*n);
        digits(y,0,img,8,11,256);
        append(16768+11*b,y);
        for(int j=0;j<88;j++)
            accumulateProduct(bs[6],slice(p.setup,88*(b%128)+j,256),slice(y,j,256));
    }
    for(int k=0;k<30;k++)
        accumulateProduct(aq,slice(p.setup,k,n),slice(z,k,n),-1);
    assert(zero(reduced(aq)));
    P response(6*z.size());
    digits(response,0,z,128,6,n);
    append(0,response);
    P opening(11*p.e0.size());
    digits(opening,0,p.e0,8,11,256);
    append(15360,opening);
    p.d0=formal(tape,opening,256);
    p.q0=p.consistency(0,p.e0);
    p.out0.assign(67*n,0);
    digits(p.out0,0,p.q0,8,11,256);
    int pos=256*11;
    quotient(p.out0,pos,aq,11);
    for(const P& v:bs)quotient(p.out0,pos,v,11);
    quotient(p.out0,pos,p.d0,11);
    assert(pos==50688);
    p.f0=p.chain(p.out0,pos,bs,p.d0,11);
    assert(pos==57546368-28032*2048);
    append(28032,p.out0);
    for(int r=0;r<110;r++){
        P prod(4096);
        for(auto& [h,x]:p.S[r])accumulateProduct(prod,x,slice(p.setup,h,n));
        put(p.T,r,reduced(prod));
    }
    digits(p.td,0,p.T,16,8,256);
    p.resp.assign(256*n,0);
    p.S2.assign(30*1024*128,0);
    p.secondLevel();
}

const P& entry(const History& p,int r,int h){
    for(auto& [j,x]:p.S[r])if(h==j)return x;
    static const P zeroPoly(2048);
    return zeroPoly;
}

void inspect(const History& p,const vector<Window>& tests,const string& label,
             Input mode=Input::Signed){
    bool opening=!zero(p.e0);
    map<int,int> pivot={{109,153}};
    map<int,int> maps={{15,0},{23,64},{27,99},{28,100},{29,109}};
    int wanted=0,expanded=0;
    if(mode==Input::Single){
        wanted=7;
        expanded=7;
    }else if(mode==Input::Right){
        pivot[100]=33;
        wanted=14;
        expanded=14;
    }else if(mode==Input::Left){
        assert(opening);
        pivot[0]=90;
        pivot[64]=76;
        pivot[99]=246;
        wanted=24;
        expanded=30;
    }else{
        pivot[0]=54;
        pivot[99]=224;
        pivot[100]=33;
        if(opening)pivot[64]=76;
        wanted=opening?31:25;
        expanded=opening?37:29;
    }
    for(auto& [r,h]:pivot){
        int end=r==0?h+3:r==64?85:r==109?185:h+1;
        while(h<end&&zero(entry(p,r,h)))h++;
        assert(h<end&&!zero(slice(p.T,r,2048)));
        for(int k=0;k<110;k++){
            const P& v=entry(p,k,h);
            if(k!=r&&k!=0)assert(zero(v));
            for(Z x:v)assert(abs(x)<=64);
        }
        const P& v=entry(p,r,h);
        for(Z s:{ii,q-ii}){
            bool live=false;
            for(int j=0;j<1024;j++)live|=mod(v[j]+Wide(s)*v[j+1024])!=0;
            assert(live);
        }
    }
    int core=0,all=0;
    for(Z s:{ii,q-ii}){
        root=s;
        map<int,set<int>> eliminated;
        eliminated[0].insert(29);
        eliminated[6].insert(29);
        for(const Window& w:tests){
            if(!pivot.count(maps.at(w.source)))continue;
            auto vectorAt=[&](int b){
                vector<K> v;
                for(int j:w.columns)v.push_back(project(p.S2,b*1024+j));
                return v;
            };
            auto& gone=eliminated[w.output];
            Basis basis;
            for(int b=0;b<30;b++)if(w.source!=b&&!gone.count(b))basis.insert(vectorAt(b));
            assert(basis.insert(vectorAt(w.source)));
            assert(gone.insert(w.source).second);
            if(s==ii){
                all++;
                if(w.output!=0&&w.output!=6)core++;
            }
        }
    }
    assert(core==wanted&&all==expanded);
    cout<<label<<" T1 "<<pivot.size()<<" T2 "<<core<<" extended "<<all<<" pivots";
    for(auto [r,h]:pivot)cout<<" "<<r<<"/"<<h;
    cout<<endl;
}

void checkCompression(const History& p){
    P t(300*128);
    for(int b=0;b<30;b++){
        auto source=slice(p.S2,b,1024*128);
        if(!zero(source))put(t,b,linear(p.setup,source,1024,10));
    }
    P data(2400*128);
    digits(data,0,t,16,8,128);
    auto pair=linear(p.setup,data,2400,2);
    P reserve(data.end()-24*128,data.end());
    P matrix(48*128);
    for(int r=0;r<2;r++){
        auto src=p.setup.begin()+(2400*r+2376)*128;
        copy_n(src,24*128,matrix.begin()+24*128*r);
    }
    fill(data.end()-24*128,data.end(),0);
    auto other=linear(p.setup,data,2400,2);
    auto selected=linear(matrix,reserve,24,2);
    for(int j=0;j<256;j++)assert(pair[j]==center(other[j]+selected[j]));
    assert(!zero(slice(selected,0,128))&&!zero(slice(selected,1,128)));
    P tPrime=t;
    fill(tPrime.end()-3*128,tPrime.end(),0);
    Layout a(loadTape("fixture"),false);
    assert(a.p.S2==p.S2);
    auto actual=a.assemble(t,pair);
    auto hidden=a.assemble(tPrime,pair);
    int changes=0;
    for(int j=0;j<12*512;j++)if(slice(actual,j,128)!=slice(hidden,j,128)){
        assert(11*512+56<=j&&j<11*512+80);
        changes++;
    }
    assert(changes==24);
    auto without=a.assemble(tPrime,other);
    int affected=0;
    for(int j=0;j<12*512;j++)if(slice(hidden,j,128)!=slice(without,j,128)){
        assert(j/512==11&&fslot(j%512));
        affected++;
    }
    assert(affected>0);
    cout<<"B2 both outputs reconstructed, hidden S3 slots "<<changes
        <<", pair-dependent slots "<<affected<<endl;
}

int main(){
    auto tape=loadTape("fixture");
    auto tests=loadWindows();
    History base(tape);
    inspect(base,tests,"signed");
    checkCompression(base);
    {
        History replica=base;
        assemble(replica,tape,Input::Signed);
        assert(replica.e0==base.e0&&replica.out0==base.out0&&replica.earlier==base.earlier);
        assert(replica.T==base.T&&replica.S2==base.S2&&replica.E==base.E);
    }
    {
        History extended=base;
        assemble(extended,tape,Input::Dense);
        assert(!zero(extended.q0));
        inspect(extended,tests,"dense");
    }
    for(auto [mode,label]:vector<pair<Input,string>>{
        {Input::Single,"one-coefficient"},{Input::Left,"left"},{Input::Right,"right"}}){
        History example=base;
        assemble(example,tape,mode);
        inspect(example,tests,label,mode);
    }
    set<int> slots;
    for(const auto& w:tests)for(int j:w.columns)slots.insert(64*w.output+j/16);
    auto changed=tape;
    for(int h:slots)for(int j=0;j<2048;j++)
        changed[h*2048+j]=center(changed[h*2048+j]+j+1);
    {
        History shifted(changed);
        assert(shifted.T==base.T&&shifted.S2==base.S2&&shifted.E==base.E);
        assert(shifted.out0==base.out0&&shifted.d1==base.d1&&shifted.f1==base.f1);
        assert(linear(base.setup,base.E,240,2)==linear(shifted.setup,shifted.E,240,2));
        assert(linear(base.setup,slice(base.S2,15,1024*128),1024,10)!=
               linear(shifted.setup,slice(base.S2,15,1024*128),1024,10));
        cout<<slots.size()<<" big slots perturbed, earlier products preserved"<<endl;
    }
    {
        changed=tape;
        changed[54*2048]=center(changed[54*2048]+1);
        History moved(changed);
        assert(moved.S==base.S);
        for(int k=0;k<110;k++){
            P expected=slice(base.T,k,2048);
            if(k==0)for(int j=0;j<2048;j++)expected[j]=center(expected[j]+entry(base,k,54)[j]);
            assert(slice(moved.T,k,2048)==expected);
        }
        assert(moved.T!=base.T&&moved.S2!=base.S2);
    }
    base.coins.coords[0]=Opening::one;
    assemble(base,tape,Input::Signed);
    assert(zero(base.e0)&&zero(slice(base.T,64,2048)));
    inspect(base,tests,"zero-partials");
}
