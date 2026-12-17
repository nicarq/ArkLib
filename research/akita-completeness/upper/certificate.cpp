#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

using namespace std;
using Wide = __int128_t;
using Int = int64_t;
constexpr int dim = 256, signs = 930;
constexpr Int scale = 4096, tilt = 240000, margin = 32, unit = 1000000;
using Row = array<Int,dim>;
using Matrix = array<Row,dim>;

static int8_t source[30][1024][128], masks[30][128];
static int16_t columns[dim][signs];
static int epsilon[signs];
static Matrix gram, lower;

int weight(int i) {
    return i%4 ? 2 : 1;
}

void readInputs(const string& name) {
    ifstream file(name+".source",ios::binary), stream("masks",ios::binary);
    file.read(reinterpret_cast<char*>(source),sizeof source);
    stream.seekg(65536+110*128);
    stream.read(reinterpret_cast<char*>(masks),sizeof masks);
    assert(file && stream && file.get()==EOF && stream.get()==EOF);
    for (const auto& block : source) for (const auto& cell : block)
        for (int x : cell) assert(-16<=x && x<=16);
}

void rotatePair(int r) {
    int h=0;
    for (int b=0;b<30;b++) {
        for (int k=0;k<128;k++) if (masks[b][k]) {
            assert(h<signs && abs(masks[b][k])==1);
            epsilon[h]=masks[b][k];
            for (int i=0;i<dim;i++) {
                int t=i%128-k;
                int x=source[b][r+512*(i/128)][(t+128)%128];
                columns[i][h]=int16_t(t<0 ? -x : x);
            }
            h++;
        }
        assert(h==31*(b+1));
    }
    for (int i=0;i<dim;i++) for (int j=0;j<=i;j++) {
        int x=0;
        for (int k=0;k<signs;k++) x+=columns[i][k]*columns[j][k];
        gram[i][j]=x;
    }
}

Int rootFloor(Int n) {
    assert(n>0 && n<=tilt*scale*scale);
    Int r=Int(sqrt(double(n)));
    assert(0<=r && r<=scale*490 && r*r<=n && (r+1)*(r+1)>n);
    return r;
}

Int logCharge(Int square,Int bound) {
    assert(0<square && square<=bound);
    Wide n=unit, t=((bound-square)*n+bound-1)/bound;
    assert(t<n);
    Wide top=12*t*n*n*(n-t)+6*t*t*n*(n-t)+4*t*t*t*(n-t)+3*t*t*t*t;
    Wide bottom=12*n*n*(n-t);
    return Int((top+bottom-1)/bottom);
}

Int certificate() {
    static_assert((dim-1)*490 < margin*scale);
    Int cost=0;
    for (int i=0;i<dim;i++) {
        Int d=tilt/weight(i);
        for (int j=0;j<=i;j++) {
            Int x=((i==j ? d-margin : 0)-gram[i][j])*scale*scale;
            for (int k=0;k<j;k++) x-=lower[i][k]*lower[j][k];
            if (j==i) {
                Int diagonal=rootFloor(x);
                lower[i][i]=diagonal;
                cost+=logCharge(diagonal*diagonal,d*scale*scale);
            } else {
                Int pivot=lower[j][j];
                assert(pivot>0);
                Int entry=x/pivot;
                assert(abs(entry)<=scale*490 && abs(x-entry*pivot)<pivot);
                lower[i][j]=entry;
            }
        }
    }
    return cost;
}

int digit(int x) {
    return ((x+8)%16+16)%16-8;
}

void checkPair(int r,Int cost) {
    Int raw=0,lo=0,mid=0,high=0;
    for (int i=0;i<dim;i++) {
        int z=0;
        for (int k=0;k<signs;k++) z+=columns[i][k]*epsilon[k];
        int x=digit(z), y=digit((z-x)/16), h=(z-x-16*y)/256;
        assert(-8<=h && h<=7 && z==x+16*y+256*h);
        raw+=Int(weight(i))*z*z;
        lo+=weight(i)*x*x;
        mid+=weight(i)*y*y;
        high+=weight(i)*h*h;
    }
    cout<<r<<" "<<cost<<" "<<raw<<" "<<lo<<" "<<mid<<" "<<high<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==2);
    readInputs(argv[1]);
    for (int r=0;r<512;r++) {
        rotatePair(r);
        Int cost=certificate();
        assert(cost<=72*unit);
        checkPair(r,cost);
    }
}
