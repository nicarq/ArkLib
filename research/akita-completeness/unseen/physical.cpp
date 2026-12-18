#include "profiles.hpp"

P slot(const History& p,int row,int col) {
    for(const auto& [j,x]:p.S[row])if(j==col)return x;
    return P(2048);
}

P determinant(const vector<vector<P>>& rows,int used=0) {
    const int r=__builtin_popcount(unsigned(used));
    if(r==int(rows.size())-1){
        for(int j=0;j<int(rows.size());j++)if(!(used>>j&1))return rows[r][j];
        assert(false);
    }
    P total(4096);
    int sign=1;
    for(int j=0;j<int(rows.size());j++)if(!(used>>j&1)){
        accumulateProduct(total,rows[r][j],determinant(rows,used|(1<<j)),sign);
        sign=-sign;
    }
    return reduced(total);
}

void rootMinor(int period,const P& tape,const History& p) {
    const int size=(period+1)/2;
    vector<vector<P>> square;
    mt19937_64 rng(37081);
    P col(5*2048);
    for(int j=0;j<2560;j++)for(int k=0;k<2048;k++)col[(j%5)*2048+k]+=tape[j*2048+k];
    for(int i=0;i<period;i++){
        P x(2048,1),d(5*2048);
        if(period==2)for(auto& a:x)a=rng()%2?1:-1;
        if(period==8)for(auto& a:x)a=center(rng()%(q-1)+1);
        digits(d,0,x,128,5,2048);
        assert(!zero(d));
        P expected(11*2048);
        digits(expected,0,reduced(formal(col,d,2048)),8,11,256);
        for(int l=0;l<11;l++){
            int index=16768+11*i+l;
            assert(slot(p,index/256,index%256)==slice(expected,l,2048));
        }
        if(i<size){
            vector<P> row;
            for(int j=0;j<size;j++)row.push_back(slice(d,j,2048));
            square.push_back(row);
        }
    }
    P value=determinant(square);
    assert(mult(ii,ii)==q-1);
    cout<<"period "<<period<<" minor "<<size<<" projected nonzero coordinates";
    for(int sign:{-1,1}){
        int nz=0;
        for(int j=0;j<1024;j++)nz+=mod(value[j]+Wide(sign)*ii*value[j+1024])!=0;
        assert(nz);
        cout<<" "<<nz;
    }
    square.push_back(square.front());
    for(auto& row:square)row.push_back(row.front());
    assert(zero(determinant(square)));
    cout<<"\n";
}

void recover(const P& values,const P& original) {
    assert(values.size()==32*original.size());
    for(size_t j=0;j<original.size();j++){
        Z code=0;
        for(int k=0;k<32;k++){
            Z t=values[j+k*original.size()];
            assert(t==-1||t==0);
            code+=(-t)<<k;
        }
        assert(code==mod(-original[j]));
    }
}

void inspect(const History& p,int period) {
    int checked=0;
    for(int r=0;r<110;r++){
        if(r==65||r==109)continue;
        int step=r<60?30:r<65?11:11*period;
        for(int j=step;j<256;j++){
            assert(slot(p,r,j)==slot(p,r,j-step));
            checked++;
        }
    }
    for(int r=66;r<=97;r++)assert(slice(p.T,r,2048)==slice(p.T,r+11,2048));
    assert(slice(p.T,97,2048)==slice(p.T,108,2048));
    P left;
    for(int k=0;k<4;k++){
        auto t=reduced(p.B(k));
        left.insert(left.end(),t.begin(),t.end());
    }
    P right=reduced(p.d1),word=p.f1,z=bits(right);
    recover(word,left);
    recover(z,right);
    word.insert(word.end(),z.begin(),z.end());
    auto packed=pack(word);
    assert(packed.size()==20*2048);
    int start=(29*64+27)*2048;
    assert(equal(packed.begin(),packed.end(),p.S2.begin()+start));
    assert(!equal(packed.begin(),packed.end(),p.S2.begin()+start-2048));
    for(int j=88;j<176;j++)for(int g=0;g<8;g++)for(int which:{2,3}){
        int pos=cuts[which]*64+8*j+g;
        int row=66+j/8-11+27*(which-2);
        assert(slice(p.td,pos,256)==slice(p.td,(66+(row-66)%11)*64+8*(j%8)+g,256));
    }
    cout<<"period "<<period<<" equalities "<<checked<<" cyclic rows 32 binary words "
        <<left.size()+right.size()<<" packed bits "<<packed.size()<<"\n";
}

void bandCase(const string& name,const History& p) {
    ifstream f("../"+name+".paths");
    assert(f && (zero(p.e0)==(name=="two")));
    int total=0;
    for(int i=0;i<80;i++){
        int count;
        f>>count;
        assert(count==1||count==2);
        set<int> skip;
        while(count--){
            int r;
            f>>r;
            skip.insert(r);
        }
        int length;
        f>>length;
        assert(length>=2 && length%2==0);
        vector<int> steps(length);
        for(auto& j:steps){
            f>>j;
            assert(f && j>=16 && j<256);
        }
        for(int r=0;r<110;r++)if(!skip.count(r)){
            P sum(2048);
            for(int t=0;t<length;t++){
                auto v=slot(p,r,steps[t]);
                for(int k=0;k<2048;k++)sum[k]+=(t%2?-1:1)*v[k];
            }
            assert(zero(sum));
            total++;
        }
    }
    int unused;
    assert(!(f>>unused));
    int period=name=="two"?11:33;
    for(int r=66;r+period<=108;r++)assert(slice(p.T,r,2048)==slice(p.T,r+period,2048));
    for(int j=53;j<64;j++)assert(zero(slice(p.S2,29*64+j,2048)));
    auto block=pack(p.f1);
    assert(equal(block.begin(),block.end(),p.S2.begin()+(29*64+27)*2048));
    cout<<name<<" checked "<<total<<" column identities and T1[108] = T1["<<108-period<<"]\n";
}

int main(int argc,char** argv){
    auto tape=loadTape("fixture");
    History p(tape);
    if(argc==2){
        bandCase(argv[1],p);
        return 0;
    }
    for(int period:{1,2,8}){
        repeatBlocks(p,tape,period);
        rootMinor(period,tape,p);
        inspect(p,period);
    }
}
