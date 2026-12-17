#include "minors.hpp"
#include "source.hpp"
void save(const string& path,const P& v){
    ofstream f(path,ios::binary);
    f.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(Z));
    assert(f);
}
int main(int argc,char** argv){
    assert(argc==3);
    string d=string(argv[2])+"/";
    auto tape=loadTape(argv[1]);
    for(int m=0;m<3;m++){
        Layout a(tape,m);
        auto& p=a.p;
        P t(300*128);
        for(int i=0;i<30;i++)
            put(t,i,linear(p.setup,slice(p.S2,i,1024*128),1024,10));
        P digits2(2400*128);
        digits(digits2,0,t,16,8,128);
        auto y=linear(p.setup,digits2,2400,2);
        auto s=a.assemble(t,y);
        string dir=d+to_string(m);
        save(dir+"s2",p.S2);save(dir+"s3",s);save(dir+"t",t);
        cout<<"mode "<<m<<" F0 "<<count(p.f0.begin(),p.f0.end(),-1)<<" F1 "<<count(p.f1.begin(),p.f1.end(),-1)<<endl;
        if(m!=2)continue;
        P delta(640*2048);
        for(int r:{0,5,6}){
            auto c=Kernel::certify(p,r,a.active,&delta);
            capacities(p,c,a.active,r);
        }
        save(d+"delta",delta);
        for(int i=0;i<int(delta.size());i++)tape[i]=center(tape[i]+delta[i]);
        History b(tape,2);
        for(int r:{0,5,6})assert(!zero(slice(delta,r,512*128)));
        assert(p.T==b.T&&p.S2==b.S2&&p.E==b.E&&p.Z==b.Z);
        assert(p.f0==b.f0&&p.f1==b.f1);
        for(int j=0;j<4;j++)assert(b.B(j)==p.B(j));
        assert(linear(b.setup,p.E,240,2)==a.D);
        for(int j=0;j<30;j++)
            assert(linear(b.setup,slice(b.S2,j,1024*128),1024,10)==slice(t,j,1280));
        for(int j=0;j<6;j++)
            assert(zero(linear(delta,slice(p.Z,j,512*128),512,8)));
        assert(linear(b.setup,digits2,2400,2)!=y);
        cout<<"Reconstructed perturbation, all earlier products fixed. Nonzero changes: "<<count_if(delta.begin(),delta.end(),[](Z t){return t!=0;})<<endl;
    }
}
