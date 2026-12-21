#include <stdio.h>

int main(void) {
    unsigned long long seen = 0, total = 0, exceptions = 0, marks = 0, few = 0, split = 0;
    for (unsigned word = 0; word < (1u << 28); ++word) {
        unsigned group[16] = {0}, pos[128] = {0};
        unsigned n[2] = {0}, sides[2][4];
        unsigned mass = 1, distinct = 0, crowded = 0;
        for (unsigned i = 0; i < 4; ++i) {
            unsigned j = (word >> (7 * i)) & 127, a = j % 16, p = j / 16 % 2;
            mass *= j % 4 == 0 ? 1 : 2;
            sides[p][n[p]++] = a;
            distinct += ++pos[j] == 1;
            crowded |= ++group[a] >= 3;
        }
        ++seen;
        total += mass;
        if (distinct < 4 || crowded) marks += mass;
        if (distinct <= 2) few += mass;
        if (n[0] == 2 && n[1] == 2) {
            split += mass;
            if ((sides[0][0] ^ sides[0][1]) == 8 && (sides[1][0] ^ sides[1][1]) == 8)
                exceptions += mass;
        }
    }
    printf("%llu %llu %llu %llu %llu %llu\n", seen, total, exceptions, marks, few, split);
}
