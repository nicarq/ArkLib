#include "model/moving/history.hpp"

namespace Local {
using Slot=array<Z,1024>;
Z factor;

template<int n>
void ordinary(Wide* out,const Z* a,const Z* b) {
    if constexpr(n<=16) {
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) out[i+j]+=Wide(a[i])*b[j];
    } else {
        constexpr int m=n/2;
        Z u[m],v[m];
        for(int i=0;i<m;i++) {
            u[i]=a[i]+a[m+i];
            v[i]=b[i]+b[m+i];
        }
        Wide cross[n]={};
        ordinary<m>(out,a,b);
        ordinary<m>(out+n,a+m,b+m);
        ordinary<m>(cross,u,v);
        for(int i=0;i<n;i++) cross[i]-=out[i]+out[n+i];
        for(int i=0;i<n;i++) out[m+i]+=cross[i];
    }
}

template<size_t n>
array<Z,n> product(const array<Z,n>& a,const array<Z,n>& b) {
    Wide w[2*n]={};
    ordinary<n>(w,a.data(),b.data());
    array<Z,n> result;
    for(size_t i=0;i<n;i++) result[i]=mod(w[i]+w[i+n]*factor);
    return result;
}

template<size_t n>
array<Z,n> inverseOf(const array<Z,n>& x) {
    if constexpr(n==1) {
        return {inv(x[0])};
    } else {
        constexpr int m=n/2;
        array<Z,m> a,b;
        for(int j=0;j<m;j++) {
            a[j]=x[2*j];
            b[j]=x[2*j+1];
        }
        auto d=product(a,a),e=product(b,b);
        for(int j=0;j<m;j++)
            d[j]=minusq(d[j],j?e[j-1]:mult(factor,e[m-1]));
        auto u=inverseOf(d);
        a=product(a,u);
        b=product(b,u);
        array<Z,n> r;
        for(int j=0;j<m;j++) {
            r[2*j]=a[j];
            r[2*j+1]=minusq(0,b[j]);
        }
        return r;
    }
}

Slot projectSlot(const P& raw,int slot) {
    Slot x;
    for(int i=0;i<1024;i++)
        x[i]=mod(raw.at(2048*slot+i)+Wide(factor)*raw.at(2048*slot+1024+i));
    return x;
}

void verifyProduct(const P& tape) {
    P y(4096);
    accumulateProduct(y,slice(tape,0,2048),slice(tape,1,2048));
    auto a=projectSlot(tape,0),b=projectSlot(tape,1);
    assert(product(a,b)==projectSlot(reduced(y),0));
    Slot one{};
    one[0]=1;
    assert(product(a,inverseOf(a))==one);
}

struct Rows {
    vector<vector<Slot>> basis;
    int dim=0;
    explicit Rows(int n) : basis(n) {}
    bool add(vector<Slot> x) {
        const int n=basis.size();
        for(int j=0;j<n;j++) {
            if(x[j]==Slot{}) continue;
            if(basis[j].empty()) {
                auto y=inverseOf(x[j]);
                for(int k=j;k<n;k++) x[k]=product(x[k],y);
                Slot one{};
                one[0]=1;
                assert(x[j]==one);
                basis[j]=std::move(x);
                dim++;
                return true;
            }
            for(int k=j+1;k<n;k++) {
                auto v=product(basis[j][k],x[j]);
                for(int i=0;i<1024;i++) x[k][i]=minusq(x[k][i],v[i]);
            }
        }
        return false;
    }
};

void checkMoves(const P& tape) {
    for(int u=0;u<11;u++) {
        int t=0;
        while((8*u+t)%11>6) t++;
        const int g=(8*u+t)/11,d=(8*u+t)%11;
        assert(t<=4);
        for(int move=0;move<4;move++) {
            P x=slice(tape,0,2048),y=x;
            const int shift=move==3 ? 2 : 0;
            const Z unit=Z(1)<<(3*(d+shift));
            for(int j=0;j<256;j++) {
                const int i=256*g+j;
                const Z low=d && j%2 ? -4*(Z(1)<<(3*(d-1))) : 0;
                const Z a=move<2 ? 2*move : 3;
                const Z b=j%7-4;
                x[i]=low+unit*(a+8*b);
                y[i]=x[i]+unit;
                assert(center(x[i])==x[i] && center(y[i])==y[i]);
            }
            for(int sign:{1,-1}) {
                P before=x,after=y;
                for(auto& v:before) v*=sign;
                for(auto& v:after) v*=sign;
                P start(11*2048),end(11*2048);
                digits(start,0,before,8,11,256);
                digits(end,0,after,8,11,256);
                for(int i=0;i<11*2048;i++) {
                    const int layer=i/256-8*u-t-shift;
                    Z expected=0;
                    if(layer==0) expected=sign==1 && move>=2 ? -7 : sign;
                    if(layer==1 && sign==1 && move>=2) expected=1;
                    assert(end[i]-start[i]==expected);
                }
            }
        }
    }
    cout<<"Verified both signs for 11264 word changes in eleven slots."<<endl;
}

vector<int> labels(int p) {
    vector<int> out(1024);
    if(p!=1) {
        for(int r=0;r<1024;r++) out[r]=r%p;
        return out;
    }
    ifstream input("patterns.txt");
    array<string,4> patterns;
    string code;
    for(auto& s:patterns) assert(input>>s && s.size()==8);
    assert(input>>code && code.size()==64);
    for(int r=0;r<1024;r++)
        out[r]=patterns.at(code[8*(r/128)+(r%64)/8]-'0')[r%8]-'0';
    return out;
}

P rootSlots(const P& tape,int p) {
    const auto id=labels(p);
    const int count=p==1 ? 2 : p;
    Opening::Root inputs;
    inputs.entries.clear();
    for(int r=0;r<count;r++) for(int c=0;c<2560;c++)
        inputs.entries.push_back({r,c,p==1 ? 1-2*r : 1+(r+1<p && c==1536+r)});
    auto rawOpening=Opening::Coins().rootPartials(inputs);
    const P representatives=rawOpening;
    for(int r=0;r<1024;r++) put(rawOpening,r,slice(representatives,id[r],256));
    P opening(1408*2048);
    digits(opening,0,rawOpening,8,11,256);
    ifstream f("masks",ios::binary);
    vector<P> masks(count,P(2048));
    P response(2048),total(2048);
    for(int r=0;r<1024;r++) for(int j=0;j<2048;j+=32) {
        int8_t a;
        assert(f.read(reinterpret_cast<char*>(&a),1));
        masks[id[r]][j]+=a;
        response[j]+=p==1 ? (1-2*id[r])*a : a;
    }
    for(int c=0;c<2560;c++) for(int j=0;j<2048;j++) total[j]+=tape[2048*c+j];
    P z(2560*2048);
    for(int c=0;c<2560;c++) {
        P v=response;
        if(c>=1536 && c<1536+p-1)
            for(int j=0;j<2048;j++) v[j]+=masks[c-1536][j];
        put(z,c,v);
    }
    P slots(109*256*2048);
    digits(slots,0,z,8,6,2048);
    copy(opening.begin(),opening.end(),slots.begin()+15360*2048);
    vector<P> images;
    for(int r=0;r<count;r++) {
        P v=total;
        if(p==1 && r==1) for(auto& x:v) x=-x;
        if(r+1<p) for(int j=0;j<2048;j++) v[j]+=tape[(1536+r)*2048+j];
        for(auto& x:v) x=center(x);
        P y(11*2048);
        digits(y,0,v,8,11,256);
        images.push_back(std::move(y));
    }
    for(int r=0;r<1024;r++) {
        const auto& y=images[id[r]];
        size_t start=(16768+11*r)*2048;
        if(start>=slots.size()) break;
        copy_n(y.begin(),min(y.size(),slots.size()-start),slots.begin()+start);
    }
    for(int j=0;j<640;j++) {
        int s=j/11;
        int u=p==1 ? s+64 : 59+(s+p-59%p)%p;
        assert(649<=11*u+j%11 && 11*u+j%11<1408);
        for(int b=0;b<8;b++)
            assert(images[id[128*b+s]]==images[id[128*b+u]]);
    }
    return slots;
}

void check(const P& tape,int p) {
    auto slots=rootSlots(tape,p);
    for(Z sign:{ii,q-ii}) {
        factor=sign;
        verifyProduct(tape);
        Rows all(p==1 ? 64 : 52),last(32);
        int base=0;
        for(int r=0;r<109;r++) {
            if(r==65) continue;
            vector<Slot> v;
            if(p==1) {
                for(int j=0;j<256;j+=4) v.push_back(projectSlot(slots,256*r+j));
                if(r>=66) {
                    vector<Slot> unused;
                    for(int j=224;j<256;j++) unused.push_back(projectSlot(slots,256*r+j));
                    last.add(std::move(unused));
                }
            } else {
                for(int j=204;j<256;j++) v.push_back(projectSlot(slots,256*r+j));
                if(r>=66 && r<98) last.add(vector<Slot>(v.begin()+20,v.end()));
            }
            all.add(std::move(v));
            if(r==64) {
                assert(all.dim<=9);
                base=all.dim;
                cout<<(p==1 ? "Signed rank " : "Period ")<<p<<" sign "<<factor<<" initial "<<all.dim;
            }
        }
        if(p==4) assert(all.dim<=20 && last.dim<=11);
        else assert(last.dim==32 && all.dim==base+43);
        cout<<" extended "<<all.dim<<" unused "<<last.dim<<endl;
    }
}
}

int main() {
    P tape=loadTape("fixture");
    Local::checkMoves(tape);
    for(int p:{1,4,5,11}) Local::check(tape,p);
}
