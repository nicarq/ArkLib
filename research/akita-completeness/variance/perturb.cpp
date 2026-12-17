#include "profiles.hpp"

void fillCase(History& p,const P& tape,const string& name) {
    if(name=="constant"||name=="alternating"||name=="field"){
        repeatBlocks(p,tape,name=="constant"?1:name=="alternating"?2:8);
    }else if(name=="zero"||name=="single"||name=="left"||name=="right"||name=="dense"){
        if(name=="zero")p.coins.coords[0]=Opening::one;
        Input mode=name=="dense"?Input::Dense:name=="left"?Input::Left:
                   name=="right"?Input::Right:name=="single"?Input::Single:Input::Signed;
        assemble(p,tape,mode);
    }else{
        assert(name=="signed"||name.rfind("scatter",0)==0);
    }
}

int main(int argc,char** argv) {
    assert(argc==3);
    bool projected=string(argv[2])=="project";
    assert(projected||string(argv[2])=="all");
    string name=argv[1];
    auto tape=loadTape("fixture");
    History p(tape);
    fillCase(p,tape,name);
    certify(p,name);
    ofstream source(name+".source",ios::binary);
    for(auto x:p.S2)source.put(char(int8_t(x)));
    assert(source.good());
    source.close();
    set<int> slots,images;
    ifstream in(name+".free");
    int b,a,j;
    while(in>>b>>a>>j){
        slots.insert(64*a+j/16);
        images.insert(10*b+a);
    }
    assert(in.eof()&&!slots.empty());
    bool paired=name=="constant"||name=="alternating"||name=="field";
    mt19937_64 rng(40960461);
    P x(10*128),y(10*128);
    if(projected){
        for(auto& t:x)t=rng()%q;
        for(auto& t:y)t=rng()%q;
    }
    for(int h:slots)for(int i=0;i<2048;i++){
        int index=128*(h/64)+i%128;
        int j=16*(h%64)+i/128;
        Z delta=projected?center(x[index]+(j+1)*y[index]):Z(1+rng()%(q-1));
        int k=2048*h+i;
        tape[k]=center(tape[k]+delta);
        if(paired)tape[k+440*2048]=center(tape[k+440*2048]-delta);
    }
    History other(tape);
    fillCase(other,tape,name);
    assert(p.S==other.S&&p.T==other.T&&p.d0==other.d0&&p.d1==other.d1);
    assert(p.S2==other.S2&&p.Z==other.Z&&p.E==other.E);
    for(int r=0;r<30;r++){
        auto input=slice(p.S2,r,1024*128);
        auto left=linear(p.setup,input,1024,10);
        auto right=linear(other.setup,input,1024,10);
        for(int k=0;k<10;k++){
            bool changed=slice(left,k,128)!=slice(right,k,128);
            assert(changed==bool(images.count(10*r+k)));
        }
    }
    cout<<name<<"\t"<<slots.size()<<"\t"<<images.size()<<"\t"<<300-images.size()<<"\n";
}
