void recordDigits(const History& p, const string& name) {
    array<int,8> active{};
    for (int r=0;r<60;r++) {
        for (const auto& cell:p.S[r]) {
            if (!zero(cell.second)) {
                active[r%8]++;
                break;
            }
        }
    }
    ofstream data(name+".counts");
    for (int n:active) data<<n<<" ";
    assert(data.good());
    if (name!="constant"&&name!="alternating"&&name!="field") return;
    vector<P> original(30,P(2048));
    for (const auto& [j,v]:p.S[0]) if (j<30) original[j]=v;
    for (int r=0;r<60;r++) {
        vector<P> row(256,P(2048));
        for (const auto& [j,v]:p.S[r]) row[j]=v;
        for (int j=0;j<256;j++) assert(row[j]==original[(256*r+j)%30]);
    }
    ofstream digits(name+".cycle",ios::binary);
    for (const auto& cell:original) {
        for (auto v:cell) {
            assert(-4<=v&&v<=3);
            digits.put(char(int8_t(v)));
        }
    }
    assert(digits.good());
}
