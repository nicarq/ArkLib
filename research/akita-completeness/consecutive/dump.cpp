#include "../moving/system.hpp"
void save(const string& path,const P& v){
    ofstream f(path,ios::binary);
    f.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(Z));
    assert(f);
}
int main(int argc,char** argv){
    assert(argc==3);
    string d=string(argv[2])+"/";
    auto tape=loadTape(argv[1]);
    {
        Layout a(tape);
        auto& p=a.p;
        P t(300*128);
        for(int i=0;i<30;i++)
            put(t,i,linear(p.setup,slice(p.S2,i,1024*128),1024,10));
        P digits2(2400*128);
        digits(digits2,0,t,16,8,128);
        auto y=linear(p.setup,digits2,2400,2);
        auto s=a.assemble(t,y);
        string dir=d;
        save(dir+"s2",p.S2);save(dir+"s3",s);save(dir+"t",t);
        cout<<"F0 "<<count(p.f0.begin(),p.f0.end(),-1)<<" F1 "<<count(p.f1.begin(),p.f1.end(),-1)<<endl;
        save(d+"e0",p.e0);save(d+"e1",p.e1);save(d+"e2",p.e2);save(d+"q1",p.q1);
        save(d+"d0",p.d0);save(d+"d1",p.d1);save(d+"out0",p.out0);
        save(d+"t0",p.earlier);
        save(d+"t1",p.T);
        save(d+"z2",p.Z);
        save(d+"d2",a.D);
    }
}
