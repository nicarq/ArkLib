#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
using namespace std;
using Slots = uint64_t;

int main() {
  for (int family : {0, 1, 2})
    for (int include_opening : {0, 1}) {
      int first_rows = 0, second_rows = 0, single_column = 0, column_pair = 0,
          cells = 0, columns = 0, addresses = 0, higher = 0;
      int clean_bands = 10, dense_bands = 0;
      for (int block = 0; block < 1024; block++)
        for (int location = 0; location < (family ? 512 : 2560); location++) {
          array<bool, 110> active_rows{};
          array<bool, 256> active_columns{};
          array<Slots, 30> second_source{};
          array<Slots, 10> observed{};
          auto expose = [&](int i) {
            if (i < 640)
              observed[i / 64] |= Slots(1) << (i % 64);
          };
          auto mark_first = [&](int i) {
            assert(0 <= i && i < 110 * 256);
            active_rows[i / 256] = true;
            active_columns[i % 256] = true;
            expose(i % 256);
          };
          int k = family ? location * 5 : location;
          for (int p = k; p < k + (family ? 5 : 1); p++) {
            expose(p);
            for (int l = 0; l < (family == 2 ? 5 : 3); l++)
              mark_first(6 * p + l);
          }
          if (include_opening)
            for (int j = 0; j < 11; j++) {
              mark_first(15360 + (11 * block + j) / 8);
              expose((11 * block + j) / 8);
            }
          for (int j = 0; j < 11; j++) {
            mark_first(16768 + 11 * block + j);
            expose((block % 128) * 11 + j);
          }
          for (int i = 0; i < 32; i++)
            expose(i);
          for (int j = 28032; j <= 28098; j++)
            mark_first(j);
          auto mark_second = [&](int i) {
            assert(i >= 0 && i < 30 * 64);
            second_source[i / 64] |= Slots(1) << (i % 64);
          };
          int row_count = 0, active_count = 0;
          for (int j = 0; j < 256; j++)
            if (active_columns[j])
              for (int l = 0; l < 3; l++)
                mark_second(j * 3 + l);
          for (int i = 0; i < 110; i++)
            if (active_rows[i]) {
              row_count++;
              int start = i >= 82 ? 82 : i >= 55 ? 55 : i >= 27 ? 27 : 0;
              for (int j = 0; j < 2; j++) {
                mark_second(768 + 2 * i + j);
                expose(2 * i + j);
              }
              for (int j = 0; j < 8; j++) {
                mark_second(988 + 8 * i + j);
                expose(8 * (i - start) + j);
              }
            }
          for (int i = 1868; i < 1909; i++)
            mark_second(i);
          array<int, 64> count_by_column{};
          for (Slots m : second_source)
            if (m) {
              active_count++;
              while (m) {
                count_by_column[countr_zero(m)]++;
                m &= m - 1;
              }
            }
          int touched = 0, high = 0, clean = 0, narrow = 0;
          for (int i = 0; i < 10; i++) {
            int count = popcount(observed[i]);
            touched += count;
            if (i >= 4)
              high += count;
            if (!count)
              clean++;
            if (count >= 32)
              narrow++;
          }
          for (int j = 0; j < 32; j++) {
            single_column = max(
                {single_column, count_by_column[j], count_by_column[j + 32]});
            column_pair =
                max(column_pair, count_by_column[j] + count_by_column[j + 32]);
          }
          first_rows = max(first_rows, row_count);
          second_rows = max(second_rows, active_count);
          cells = max(cells, accumulate(count_by_column.begin(),
                                        count_by_column.end(), 0));
          columns = max(columns, int(count(active_columns.begin(),
                                           active_columns.end(), true)));
          addresses = max(addresses, touched);
          higher = max(higher, high);
          clean_bands = min(clean_bands, clean);
          dense_bands = max(dense_bands, narrow);
        }
      const int index = family * 2 + include_opening;
      constexpr array<array<int, 10>, 6> expected{{
          {5, 81, 16, 10, 15, 328, 164, 12, 3, 3},
          {6, 84, 20, 10, 16, 347, 175, 15, 1, 3},
          {5, 93, 17, 11, 17, 364, 174, 16, 2, 4},
          {6, 96, 20, 11, 18, 383, 185, 19, 1, 4},
          {5, 103, 17, 11, 17, 394, 182, 16, 2, 4},
          {6, 106, 21, 12, 18, 413, 194, 19, 1, 4},
      }};
      const array values{first_rows,  columns,    second_rows, single_column,
                         column_pair, cells,      addresses,   higher,
                         clean_bands, dense_bands};
      assert(values == expected[index]);
      constexpr array names{"digit", "monomial", "packet"};
      printf("%s opening=%d", names[family], include_opening);
      for (int value : values)
        printf(" %d", value);
      puts("");
    }
}
