#include "model/law/prefix.hpp"

vector<P> inputs() {
    int n;
    assert(cin>>n);
    vector<P> m(1024,P(2560));
    for(int i=0;i<n;i++) {
        int r,c,x;
        assert(cin>>r>>c>>x);
        assert(0<=r && r<1024 && 0<=c && c<2560 && x && !m[r][c]);
        m[r][c]=x;
    }
    for(const P& row:m) {
        assert(!zero(row));
        for(int j=0;j<512;j++) {
            P raw(1),d(5);
            for(int k=4;k>=0;k--) raw[0]=128*raw[0]+row[5*j+k];
            assert(center(raw[0])==raw[0]);
            digits(d,0,raw,128,5,1);
            for(int k=0;k<5;k++) assert(d[k]==row[5*j+k]);
        }
    }
    return m;
}

P response(const vector<P>& m) {
    ifstream f("masks",ios::binary);
    vector<P> y(2560,P(64));
    for(const auto& row:m) {
        P mask(64);
        array<int,3> counts{};
        for(auto& z:mask) {
            int8_t x;
            assert(f.read(reinterpret_cast<char*>(&x),1) && abs(x)<=2);
            z=x;
            counts[abs(x)]++;
        }
        assert(counts[1]==31 && counts[2]==10);
        for(int j=0;j<2560;j++) if(row[j]) {
            for(int k=0;k<64;k++) y[j][k]+=row[j]*mask[k];
        }
    }
    P slots(60*256*128);
    Z peak=0;
    for(int c=0;c<2560;c++) {
        P full(2048),dec(6*2048);
        for(int i=0;i<64;i++) {
            full[32*i]=y[c][i];
            peak=max(peak,abs(y[c][i]));
        }
        digits(dec,0,full,8,6,2048);
        for(int i=0;i<6*2048;i++) {
            if(i%16) assert(!dec[i]);
            else slots[6*c*128+i/16]=dec[i];
        }
    }
    assert(peak==128);
    return slots;
}

int windowRank(const P& table,int start) {
    Field::Basis basis;
    for(int r=0;r<60;r++) {
        vector<Field::K> row;
        for(int j=start;j<start+48;j++) row.push_back(Field::project(table,r*256+j));
        if(r<36) assert(all_of(row.begin(),row.end(),Field::null));
        else assert(basis.insert(row));
    }
    return int(basis.rows.size());
}

int main(int argc,char** argv) {
    assert(argc==2);
    int missing=stoi(argv[1]);
    P table=response(inputs());
    auto row=[&](int i){return slice(table,i,256*128);};
    int count=0;
    for(int i=0;i<60;i++) {
        if(zero(row(i))) count++;
        if(i<36) for(int j=0;j<256;j++) if(27<=j%64 && j%64<47)
            assert(zero(slice(table,256*i+j,128)));
    }
    assert(count==missing);
    for(Z sign:{ii,q-ii}) {
        Field::root=sign;
        assert(windowRank(table,16)==24 && windowRank(table,80)==24);
    }
    set<int> copies,covered;
    for(int r=0;r<512;r++) {
        int first=r<448?16:15;
        for(int b=first;b<first+7;b++) {
            int x=(1024*b+r-15808)/128;
            int y=(1024*b+r+512-15808)/128;
            assert(x>=0 && y==x+4 && y<60);
            if(!zero(row(x)) && row(x)==row(y)) {
                covered.insert(r);
                copies.insert(x);
            }
        }
    }
    assert(int(copies.size())==16-missing);
    assert(covered.size()==512);
    cout<<"Missing "<<count<<", equal nonzero pairs "<<copies.size()
        <<", affected positions "<<covered.size()<<", both minors rank 24, peak 128\n";
}
