#include "tools.hpp"
#include <map>

using Matrix = vector<vector<uint32_t>>;

void singleImage(const History& p) {
    set<int> costs;
    P common = slice(p.earlier,60,2048);
    for (int b=0; b<8; b++) for (int s=59; s<128; s++) {
        int v=1+(b==(s-59)%8);
        assert(zero(subtract(slice(p.earlier,128*b+s,2048),v,common)));
    }
    int total=0;
    for (int s=59; s<67; s++) {
        array<P,8> x,e;
        for (int c=0; c<8; c++) {
            x[c]=slice(common,c,256);
            e[c]=slice(p.e0,8*s+c,256);
            for (int b=0; b<8; b++)
                assert(zero(subtract(raw(p,b,8*s+c),1+(b==s-59),x[c])));
        }
        int r=0;
        for (int j=0; j<256 && r<8; j++) {
            int k=r;
            while (k<8 && e[k][j]==0) k++;
            if (k==8) continue;
            swap(e[r],e[k]);
            swap(x[r],x[k]);
            for (int l=r+1; l<8; l++) {
                Z a=mult(mod(e[l][j]),inv(mod(e[r][j])));
                e[l]=subtract(e[l],a,e[r]);
                x[l]=subtract(x[l],a,x[r]);
            }
            r++;
        }
        costs.insert(r);
        assert(r<=4);
        Matrix shifts;
        for (int j=r; j<8; j++) {
            assert(zero(e[j]));
            for (int d=0; d<256; d++) {
                vector<uint32_t> row(511);
                for (int h=0; h<256; h++) row[h+d]=mod(x[j][h]);
                shifts.push_back(std::move(row));
            }
        }
        int dim=pivotCount(shifts,511);
        assert(dim==511);
        total+=dim;
    }
    cout << "one shared image at 69 positions, eight independent direction vectors" << endl;
    cout << "opening ranks " << *costs.begin() << " to " << *costs.rbegin()
         << ", sum of ordinary ranks " << total << endl;
}

void digitRank(const History& p, const P& tape, const string& scenario) {
    bool rotating=scenario=="rotating", shifted=scenario=="shifted";
    assert(rotating || shifted || scenario=="chain");
    const P shared=shifted ? slice(tape,640,2048) : P(2048);
    P openings(11*p.e0.size());
    digits(openings,0,p.e0,8,11,256);
    Matrix a;
    int wraps=0,broken=0;
    map<pair<int,int>,int> duplicate;
    for (int s=59; s<128; s++) for (int c=0; c<8; c++) {
        array<P,8> values;
        for (int b=0; b<8; b++) values[b]=raw(p,b,8*s+c);
        if (rotating) {
            vector<pair<int,int>> equal;
            for (int b=0; b<8; b++) for (int j=b+1; j<8; j++)
                if (values[b]==values[j]) equal.emplace_back(b,j);
            assert(equal.size()==1);
            if (!c) duplicate[equal.front()]++;
        } else for (int b=0; b<4; b++) for (int k=0; k<256; k++) {
            Z y=b<3 ? values[b][k]+values[b+1][k] : -2*values[b][k];
            y+=(b==3 ? 1 : -1)*shared[256*c+k];
            assert(center(y)==values[b+4][k]);
            wraps+=y!=center(y);
        }
        for (int l=0; l<10; l++) {
            int h=88*s+11*c+l;
            assert(h/8>=649 && h/8<1408);
            auto e=slice(openings,h,256);
            vector<uint32_t> row;
            for (int k=0; k<256; k++) {
                if (k%64==0) row.push_back(mod(e[k]));
                else assert(e[k]==0);
            }
            array<P,8> planes;
            for (int b=0; b<8; b++) {
                planes[b]=block(p,b,h);
                for (auto v:planes[b]) {
                    assert(v>=-4 && v<=3);
                    row.push_back(mod(v));
                }
            }
            if (!shifted && !rotating) for (int b=0; b<4; b++) for (int k=0; k<256; k++) {
                Z v=b<3 ? planes[b][k]+planes[b+1][k] : -2*planes[b][k];
                broken+=v!=planes[b+4][k];
            }
            assert(row.size()==2052);
            a.push_back(std::move(row));
        }
    }
    assert(a.size()==5520);
    if (rotating) {
        assert(duplicate.size()==28);
        for (const auto& entry : duplicate) assert(entry.second==2 || entry.second==3);
        cout << "one duplicate pair at each position, all 28 pairs occur two or three times" << endl;
    } else {
        assert(wraps>0 && (shifted || broken>0));
        cout << "raw identities " << 69*8*256*4 << ", modular wraps " << wraps << endl;
        if (shifted) cout << "all 69 positions share setup entry 640" << endl;
        else cout << broken << " digit identities would fail under linear digit decomposition" << endl;
    }
    Matrix first;
    for (auto& row:a) first.emplace_back(row.begin(),row.begin()+4);
    int m=pivotCount(first,4);
    int n=pivotCount(a,2052);
    assert(n==m+2048);
    cout << "5520 pieces, opening rank " << m << ", augmented rank " << n << endl;
}

int main(int argc,char** argv) {
    assert(argc==2);
    auto tape=loadTape("fixture");
    History p(tape);
    auto input=slice(p.S2,15,1024*128);
    auto out=linear(p.setup,input,1024,10);
    assert(p.input.blocks.size()==1024 && out.size()==1280 && !zero(out));
    if (string(argv[1])=="single") singleImage(p);
    else digitRank(p,tape,argv[1]);
}
