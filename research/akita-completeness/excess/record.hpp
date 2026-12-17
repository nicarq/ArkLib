#include "digit_record.hpp"

void saveSource(const History& p,const string& name) {
    recordDigits(p,name);
    ofstream out(name+".source",ios::binary);
    assert(p.S2.size()==30*1024*128);
    for (auto v:p.S2) {
        assert(-16<=v&&v<=16);
        out.put(char(int8_t(v)));
    }
    assert(out.good());
}
