#include "model/law/prefix.hpp"

struct Input {
    int rank,period,marker;
    array<int,20> blocks;
    vector<int> tags;
    vector<vector<pair<int,int>>> rows;
    explicit Input() : rows(1024) {
        assert(cin>>rank>>period>>marker);
        assert(1003<=rank && rank<=1024 && period%128==0 && 1024<=period && period<=2560);
        for(int& v:blocks) assert(cin>>v && 0<=v && 128*v<period);
        tags.resize(period);
        for(int& v:tags) assert(cin>>v && -1<=v && v<rank);
        for(int i=0;i<1024;i++) {
            if(i<rank) {
                rows[i].emplace_back(i,1);
                continue;
            }
            int n,sum=0;
            assert(cin>>n && 0<n && n<=rank);
            set<int> seen;
            for(int t=0;t<n;t++) {
                int j,a;
                assert(cin>>j>>a && 0<=j && j<rank && abs(a)<=2);
                assert(seen.insert(j).second);
                rows[i].emplace_back(j,a);
                sum+=a;
            }
            assert(sum==1);
        }
    }
    int address(int c) const {
        return blocks[c/128]*128+c%128;
    }
};

P rotateBy(const P& x,int shift) {
    int n=x.size();
    P out(n);
    for(int i=0;i<n;i++) out[(i+shift)%n]=((i+shift)/n%2?-1:1)*x[i];
    return out;
}

void addScaled(P& dest,const P& x,int k) {
    assert(dest.size()==x.size());
    for(int j=0;j<int(x.size());j++) dest[j]+=k*x[j];
}

P unit(int i) {
    P x(128);
    x[0]=x[2]=x[2*(3+i/64)]=1;
    return rotateBy(x,2*(i%64));
}

P mask(ifstream& f) {
    P x(128);
    array<int,3> counts{};
    for(int i=0;i<64;i++) {
        int8_t v;
        assert(f.read(reinterpret_cast<char*>(&v),1) && abs(v)<=2);
        counts[abs(v)]++;
        x[2*i]=v;
    }
    assert(counts[1]==31 && counts[2]==10);
    return x;
}

vector<P> responses(const Input& m) {
    ifstream f("masks",ios::binary);
    P common(128);
    vector<P> individual(m.rank,P(128)),terms;
    set<P> units;
    for(int i=0;i<1024;i++) {
        P v=unit(i);
        assert(units.insert(v).second);
        if(i%2) assert(v==rotateBy(unit(i-1),2));
        auto z=convolution(v,mask(f));
        addScaled(common,z,1);
        terms.push_back(z);
        z=rotateBy(z,1);
        for(auto [j,k]:m.rows[i]) addScaled(individual[j],z,k);
    }
    vector<P> out;
    for(int c=0;c<2560;c++) {
        int col=m.address(c),t=m.tags[col];
        P z=col==m.marker?rotateBy(common,2):common;
        if(t>=0) addScaled(z,individual[t],1);
        out.push_back(z);
    }
    for(int c:{0,45,128*6,1408,2559}) {
        int col=m.address(c);
        P z(128);
        for(int i=0;i<1024;i++) {
            addScaled(z,rotateBy(terms[i],2*(col==m.marker)),1);
            for(auto [t,k]:m.rows[i])
                if(m.tags[col]==t) addScaled(z,rotateBy(terms[i],1),k);
        }
        assert(z==out[c]);
    }
    return out;
}

P assemble(const vector<P>& z) {
    P slots(60*256*128);
    Z peak=0;
    for(int c=0;c<2560;c++) {
        for(Z x:z[c]) peak=max(peak,abs(x));
        digits(slots,6*c*128,z[c],8,6,128);
        if(c%53==0) {
            P expanded(2048),digitsFull(6*2048);
            for(int k=0;k<128;k++) expanded[16*k]=z[c][k];
            digits(digitsFull,0,expanded,8,6,2048);
            for(int i=0;i<6*2048;i++)
                assert(digitsFull[i]==(i%16?0:slots[6*c*128+i/16]));
        }
    }
    assert(peak<=6402);
    cout<<"L0 maximum absolute value "<<peak<<"\n";
    return slots;
}

int main() {
    Input m;
    auto slots=assemble(responses(m));
    int p=m.period*3/128;
    for(int r=0;r<60;r++) {
        int mapped=3*m.blocks[r/3]+r%3;
        assert(mapped<p && slice(slots,r,256*128)==slice(slots,mapped,256*128));
    }
    set<int> labels;
    for(int start:{11,38})
        for(int x=start;x<start+16;x++) labels.insert(3*m.blocks[x/3]+x%3);
    for(Z sign:{ii,q-ii}) {
        Field::root=sign;
        for(int s:{18,132}) {
            vector<vector<Field::K>> rows(p);
            for(int x=0;x<p;x++) {
                for(int y=0;y<p;y++) rows[x].push_back(Field::project(slots,256*x+s+2*y));
                for(int i=0;i<x;i++) {
                    auto pivot=rows[x][i];
                    for(int y=i;y<p;y++) {
                        auto sub=Field::times(rows[i][y],pivot);
                        for(int d=0;d<64;d++) rows[x][y][d]=minusq(rows[x][y][d],sub[d]);
                    }
                    assert(Field::null(rows[x][i]));
                }
                assert(!Field::null(rows[x][x]));
                auto inv=Field::inverse(rows[x][x]);
                for(int y=x;y<p;y++) rows[x][y]=Field::times(rows[x][y],inv);
            }
        }
        Field::Basis both;
        for(int start:{11,38}) {
            Field::Basis band;
            for(int x=start;x<start+16;x++) {
                vector<Field::K> row;
                for(int j=32;j<256;j++) row.push_back(Field::project(slots,256*x+j));
                assert(band.insert(row));
                both.insert(std::move(row));
            }
        }
        assert(both.rows.size()==labels.size());
    }
    cout<<"Input rank parameter "<<m.rank<<", early rank "<<p<<", leading pivots "<<4*p
        <<", first and second bands individually 16, combined "<<labels.size()<<" in both projections\n";
}
