void verifyReadout(const History& p, const string& name) {
    array<int,6> contents{};
    array<int,8> labels{};
    for (int r=0;r<60;r++) {
        for (const auto& cell : p.S[r]) {
            if (!zero(cell.second)) {
                labels[r%8]++;
                break;
            }
        }
    }
    array<P,30> masks;
    for (int b=0;b<30;b++) {
        masks[b]=p.mask(2,b);
        assert(count_if(masks[b].begin(),masks[b].end(),[](Z a){return abs(a)==1;})==31);
    }
    for (int j=0;j<1024;j++) {
        array<int,128> z{};
        int scale=32;
        for (int b=0;b<30;b++) {
            auto source=&p.S2[(1024*b+j)*128];
            for (int i=0;i<128;i++) {
                assert(abs(source[i])<=16);
                while (source[i]%scale) scale/=2;
            }
            for (int k=0;k<128;k++) {
                int v=masks[b][k];
                if (!v) continue;
                assert(abs(v)==1);
                for (int i=0;i<128;i++)
                    z[(i+k)%128]+=(i+k<128 ? v : -v)*source[i];
            }
        }
        contents[__builtin_ctz(unsigned(scale))]++;
        P raw(3*128);
        for (int i=0;i<128;i++) {
            assert(z[i]%scale==0 && -2184<=z[i] && z[i]<=1911);
            int v=z[i];
            for (int d=0;d<3;d++) {
                int digit=((v+8)%16+16)%16-8;
                raw[d*128+i]=digit;
                v=(v-digit)/16;
            }
            assert(v==0);
            int low=raw[i]+16*raw[i+128];
            assert((z[i]-low)%(8*scale)==0);
        }
        assert(pack(raw)==slice(p.Z,j,3*128));
    }
    ofstream out(name+".check");
    for (int n:labels) out<<n<<" ";
    for (int n:contents) out<<n<<" ";
    assert(out.good());
}
