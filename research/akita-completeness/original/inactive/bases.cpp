#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Count = unsigned __int128;
using Words = vector<int>;
Count choose[129][32];

string decimal(Count n) {
  return n < 10 ? to_string(int(n)) : decimal(n / 10) + to_string(int(n % 10));
}

vector<Count> histogram(const Words &kernel, int cap) {
  Words prefixes{1};
  for (int x : kernel)
    for (int p = (256 + x) / 2; p > 1; p /= 2)
      prefixes.push_back(p);
  sort(prefixes.begin(), prefixes.end());
  prefixes.erase(unique(prefixes.begin(), prefixes.end()), prefixes.end());
  const int size = prefixes.size();
  vector<array<int, 2>> next(size), outside(size);
  for (int s = 0; s < size; ++s) {
    for (int x : {0, 1}) {
      int p = 2 * prefixes[s] + x;
      outside[s][x] = !binary_search(kernel.begin(), kernel.end(), p - 256);
      while (!binary_search(prefixes.begin(), prefixes.end(), p)) {
        int half = 1 << (30 - __builtin_clz(p));
        p = half + p % half;
      }
      next[s][x] =
          lower_bound(prefixes.begin(), prefixes.end(), p) - prefixes.begin();
    }
  }
  vector<Count> a(size * 32 * cap), b(a.size());
  a[0] = 1;
  for (int j = 0; j < 103; ++j) {
    fill(b.begin(), b.end(), 0);
    for (int s = 0; s < size; ++s) {
      for (int x : {0, 1}) {
        int delta = j < 7 ? 0 : outside[s][x];
        int end = min(cap - delta, max(1, j - 6));
        for (int i = 0; i < min(32 - x, j + 1); ++i) {
          auto src = a.data() + (s * 32 + i) * cap;
          auto dst = b.data() + (next[s][x] * 32 + i + x) * cap + delta;
          for (int k = 0; k < end; ++k)
            dst[k] += src[k];
        }
      }
    }
    swap(a, b);
  }
  vector<Count> hist(cap);
  for (int i = 6; i <= 31; ++i)
    for (int s = 0; s < size; ++s)
      for (int k = 0; k < cap; ++k)
        hist[k] += a[(s * 32 + i) * cap + k] * choose[25][31 - i];
  return hist;
}

int reverse_bits(int x) {
  int y = 0;
  for (int j = 0; j < 8; ++j)
    y = 2 * y + ((x >> j) & 1);
  return y;
}

int shards, shard, index_in_list;
Count cost[10];
int counts[10];

void kernels(const Words &space, int last, int r) {
  Words reversed = space;
  for (int &x : reversed)
    x = reverse_bits(x);
  sort(reversed.begin(), reversed.end());
  if (space <= reversed && index_in_list++ % shards == shard) {
    int multiplicity = 1 + (space != reversed);
    counts[r] += multiplicity;
    auto h = histogram(space, 6 * r);
    for (int k = 0; k < 6 * r; ++k) {
      cost[r] += multiplicity * h[k];
      if (r == 8 && k < 42)
        cost[9] += h[k];
    }
  }
  if (r == 5)
    return;
  for (int x = last + 1; x < 256; ++x) {
    if (any_of(space.begin(), space.end(), [x](int y) { return (x ^ y) < x; }))
      continue;
    Words child = space;
    for (int y : space)
      child.push_back(x ^ y);
    sort(child.begin(), child.end());
    kernels(child, x, r - 1);
  }
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  shards = stoi(argv[1]);
  shard = stoi(argv[2]);
  for (int i = 0; i <= 128; ++i) {
    choose[i][0] = 1;
    for (int j = 1; j <= min(i, 31); ++j)
      choose[i][j] = choose[i - 1][j] + choose[i - 1][j - 1];
  }
  for (int u = 1; u < 256; ++u) {
    if (__builtin_popcount(u) <= 1 || u % shards != shard)
      continue;
    Words kernel;
    for (int x = 0; x < 256; ++x)
      if (!__builtin_parity(u & x))
        kernel.push_back(x);
    auto h = histogram(kernel, 14);
    int thresholds[] = {0, 6, 8, 10, 14};
    for (int r = 1; r <= 4; ++r) {
      ++counts[r];
      for (int k = 0; k < thresholds[r]; ++k)
        cost[r] += (thresholds[r] - k) * h[k];
    }
  }
  kernels({0}, 0, 8);
  for (int i = 1; i <= 9; ++i)
    cout << i << " " << counts[i] << " " << decimal(cost[i]) << "\n";
}
