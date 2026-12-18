#include "model/moving/history.hpp"

namespace Sample {
using Label = vector<int>;

vector<P> aggregates(const vector<int8_t>& masks, int period) {
    vector<P> sums(period,P(2048));
    for (int r=0;r<1024;++r) {
        int ones=0,twos=0;
        for (int k=0;k<64;++k) {
            int x=masks.at(64*r+k);
            assert(abs(x)<=2);
            ones+=abs(x)==1;
            twos+=abs(x)==2;
            sums[r%period][32*k]+=x;
        }
        assert(ones==31 && twos==10);
    }
    return sums;
}

P response(const vector<P>& sums, const Label& label) {
    P raw(2048), out(6*2048);
    assert(sums.size()==label.size());
    for (size_t i=0;i<label.size();++i) {
        assert(abs(label[i])==1);
        for (int j=0;j<2048;++j) raw[j]+=label[i]*sums[i][j];
    }
    assert(!zero(raw));
    digits(out,0,raw,8,6,2048);
    for (int j=0;j<2048;++j) {
        Z y=0;
        for (int t=5;t>=0;--t) y=8*y+out[2048*t+j];
        assert(y==raw[j]);
    }
    return out;
}

int rankOf(vector<Label> labels,int p) {
    vector<P> basis(p);
    int rank=0;
    for (const auto& label:labels) {
        P v;
        for (int n:label) v.push_back(mod(n));
        for (int k=0;k<p;++k) {
            if (!v[k]) continue;
            if (basis[k].empty()) {
                Z a=inv(v[k]);
                for (auto& z:v) z=mult(z,a);
                basis[k]=v;
                ++rank;
                break;
            }
            Z a=v[k];
            for (int i=k;i<p;++i) v[i]=minusq(v[i],mult(a,basis[k][i]));
        }
    }
    return rank;
}

void test(const string& name,int p,int rank,const vector<int8_t>& masks) {
    ifstream in(name+".txt");
    string text;
    in>>text;
    assert(text.size()==2560);
    vector<Label> cols;
    int free=0;
    Label a(p,1),b(p,-1);
    if (name=="complete" && p>1) {
        b=a;
        b[0]=-1;
    }
    for (int c=0;c<2560;++c) {
        Label l=text[c]=='1'?b:a;
        if (text[c]=='*' && c>=1408 && free<rank-1) l[free++]=-1;
        cols.push_back(l);
    }
    assert(rankOf(cols,p)==rank);
    assert(rankOf(vector<Label>(cols.begin()+1408,cols.end()),p)==rank);
    auto sums=aggregates(masks,p);
    auto x=response(sums,a),y=response(sums,b);
    assert(x!=y);
    vector<int> types(2560);
    vector<P> table={x,y};
    for (int c=0;c<2560;++c) {
        if (cols[c]==b) types[c]=1;
        else if (cols[c]!=a) {
            types[c]=int(table.size());
            table.push_back(response(sums,cols[c]));
        }
    }
    int checked=0;
    for (int r=0;r<60;++r) for (int j=0;j<256;++j) {
        int c=(256*r+j)/6,t=(256*r+j)%6;
        if (text[c]=='*') continue;
        const auto& z=table.at(types[c]);
        int k=j/2,u=2*((128*r+k)%3)+j%2,h=(128*r+k)/3;
        assert(c==h && t==u);
        for (int i=0;i<2048;++i) {
            Z d=x[2048*u+i],delta=y[2048*u+i]-d;
            assert(z[2048*t+i]==d+(text[h]-'0')*delta);
        }
        ++checked;
    }
    assert(checked==(name=="complete"?15360:12960));
    cout<<name<<" row period "<<p<<" root and tail rank "<<rank<<" slots "<<checked<<endl;
}
}

int main() {
    ifstream data("masks",ios::binary);
    vector<int8_t> masks(65536);
    data.read(reinterpret_cast<char*>(masks.data()),masks.size());
    assert(data);
    Sample::test("complete",1,1,masks);
    Sample::test("complete",8,2,masks);
    for (int r=1;r<=16;++r) Sample::test("partial",16,r,masks);
}
