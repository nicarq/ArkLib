#include "model/law/prefix.hpp"
#include "affine.hpp"

vector<P> loadMasks() {
    ifstream input("masks", ios::binary);
    vector<P> masks(1024,P(64));
    for (auto& mask : masks) {
        int8_t v[64];
        assert(input.read(reinterpret_cast<char*>(v),sizeof(v)));
        copy(v,v+64,mask.begin());
        for (int a : {0,1,2}) {
            int n = count_if(mask.begin(),mask.end(),[a](Z x){return abs(x)==a;});
            assert(n==(a==0 ? 23 : a==1 ? 31 : 10));
        }
    }
    return masks;
}

P expand(const P& p) {
    P x(2048);
    for (int k=0;k<64;k++) x[32*k]=p.at(k);
    return x;
}

Field::K projectLane(const P& p) {
    P x(128);
    for (int k=0;k<64;k++) x[2*k]=p.at(k);
    return Field::project(x,0);
}

void checkTail(const vector<P>& scalars,const vector<P>& first) {
    P weights=solve(scalars);
    weights.push_back(-1);
    for (const auto& row : scalars) {
        Wide sum=0;
        for (int j=0;j<1024;j++) sum+=Wide(weights[j])*row[j];
        assert(!mod(sum));
    }
    P witness(64);
    for (int k=0;k<64;k++) {
        Wide sum=0;
        for (int j=0;j<1024;j++) sum+=Wide(weights[j])*first[1410+j][k];
        witness[k]=center(sum);
    }
    for (Z sign : {ii,q-ii}) {
        Field::root=sign;
        assert(!Field::null(projectLane(witness)));
    }
    cout<<"Tail rank 1024 in both factors on columns 1410..2433\n";
}

P response(const vector<P>& z) {
    P slots(15360*64);
    Z peak=0;
    for (int c=0;c<2560;c++) {
        digits(slots,6*c*64,z[c],8,6,64);
        for (int k=0;k<64;k++) {
            Z x=0;
            for (int t=5;t>=0;t--) x=8*x+slots[(6*c+t)*64+k];
            assert(x==z[c][k] && -149796<=x && x<=112347);
            peak=max(peak,abs(x));
        }
    }
    cout<<"L0 response passes, maximum absolute coefficient "<<peak<<"\n";
    return slots;
}

void checkEarly(const P& slots) {
    for (Z sign : {ii,q-ii}) {
        Field::root=sign;
        for (int a=0;a<4;a++) {
            Field::Basis basis;
            for (int i=0;i<60;i++) {
                vector<Field::K> row;
                for (int j=16;j<256 && row.size()<60;j++) {
                    if (j>=64*a+14 && j<64*a+53) continue;
                    row.push_back(projectLane(slice(slots,256*i+j,64)));
                }
                assert(row.size()==60 && basis.insert(row));
            }
            assert(basis.pivots.size()==60 && !basis.insert(basis.rows[0]));
        }
        cout<<"Rank 60 on the first 60 retained slots for all four outputs, sign "<<sign<<"\n";
    }
}

void smallSet(const vector<P>& masks) {
    mt19937_64 coins(82111);
    vector<P> first(2560,P(64)),z(2560,P(64)),scalars(1023,P(1024));
    int used=0;
    for (int i=0;i<1024;i++) {
        int width=i ? 1 : 64;
        P x(width),d(5*width);
        for (int h=i ? 282 : 0;h<512;h++) {
            for (Z& v : x) v=center(coins()%q);
            used+=width;
            digits(d,0,x,128,5,width);
            for (int b=0;b<5;b++) {
                int c=5*h+b;
                if (!i) {
                    first[c]=slice(d,b,width);
                    z[c]=convolution(masks[0],first[c]);
                    if (c==45 || c==1410) {
                        assert(!zero(first[c]));
                        assert(expand(z[c])==convolution(expand(masks[0]),expand(first[c])));
                    }
                } else {
                    if (c<2434) scalars[i-1][c-1410]=mod(d[b]);
                    for (int k=0;k<64;k++) z[c][k]+=d[b]*masks[i][k];
                }
            }
        }
    }
    assert(used==268058);
    cout<<used<<" coefficients generated, zero exterior\n";
    checkTail(scalars,first);
    checkEarly(response(z));
}

void sparseIdentity(const vector<P>& masks) {
    vector<P> z(2560,P(64));
    for (int i=0;i<1024;i++) {
        int c=1410+i;
        P digitsOfWord(5);
        digits(digitsOfWord,0,P{Z(1)<<(7*(c%5))},128,5,1);
        assert(digitsOfWord[c%5]==1 && count(digitsOfWord.begin(),digitsOfWord.end(),0)==4);
        z[c]=masks[i];
    }
    z[45]=masks[0];
    P slots=response(z);
    assert(!zero(slice(slots,1,256*64)));
    for (int r=11;r<27;r++) assert(zero(slice(slots,r,256*64)));
    cout<<"Full tail rank with active column 45, yet rows 11..26 all vanish\n";
}

int main() {
    auto masks=loadMasks();
    smallSet(masks);
    sparseIdentity(masks);
    Affine::check(masks);
}
