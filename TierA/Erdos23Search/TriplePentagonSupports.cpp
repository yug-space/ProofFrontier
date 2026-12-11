// For every nonempty vertex support on a marked triple, find the maximum
// normalized alternating deletion cost, both globally and in the density band.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr unsigned n = 15;
constexpr unsigned full = (1u << n) - 1;
using Mask = std::uint64_t;

struct Ratio {
  int numerator = 0;
  int denominator = 1;
  bool below_or_equal(int num, int den) const {
    return num * denominator <= numerator * den;
  }
  void update(int num, int den) {
    if (!below_or_equal(num, den)) {
      numerator = num;
      denominator = den;
    }
  }
};

std::vector<unsigned> alternating_cuts() {
  std::vector<unsigned> result;
  for (unsigned mask = 0; mask < (1u << (n - 1)); ++mask) {
    bool valid = true;
    for (unsigned t = 0; t < 3; ++t) {
      int missed = 0;
      for (unsigned i = 0; i < 5; ++i) {
        auto x = 5 * t + i;
        auto y = 5 * t + (i + 1) % 5;
        missed += ((mask >> x ^ mask >> y) & 1u) == 0;
      }
      valid = valid && missed == 1;
    }
    if (valid)
      result.push_back(mask);
  }
  if (result.size() != 500)
    throw std::logic_error("unexpected number of cuts");
  return result;
}

int main() {
  auto cuts = alternating_cuts();
  int count;
  while (std::cin >> count) {
    if (count < 15 || count > 63)
      return 2;
    std::array<Mask, full + 1> supported{};
    std::vector<Mask> missed(cuts.size());
    for (int j = 0; j < count; ++j) {
      unsigned u, v;
      if (!(std::cin >> u >> v) || u >= v || v >= n)
        return 2;
      Mask edge = Mask{1} << j;
      for (std::size_t i = 0; i < cuts.size(); ++i)
        if (((cuts[i] >> u ^ cuts[i] >> v) & 1u) == 0)
          missed[i] |= edge;
      unsigned ends = (1u << u) | (1u << v);
      unsigned rest = full ^ ends;
      for (unsigned subset = rest;; subset = (subset - 1) & rest) {
        supported[ends | subset] |= edge;
        if (!subset)
          break;
      }
    }
    Ratio overall, band;
    for (unsigned s = 1; s <= full; ++s) {
      int total = std::popcount(s);
      int den = total * total;
      Mask edges = supported[s];
      int e = std::popcount(edges);
      bool eligible = 1243 * den < 10000 * e && 20000 * e < 3197 * den;
      int smallest = e;
      for (Mask cut : missed) {
        smallest = std::min(smallest, std::popcount(cut & edges));
        if (overall.below_or_equal(smallest, den) &&
            (!eligible || band.below_or_equal(smallest, den)))
          break;
      }
      overall.update(smallest, den);
      if (eligible)
        band.update(smallest, den);
    }
    std::cout << overall.numerator << ' ' << overall.denominator << ' '
              << band.numerator << ' ' << band.denominator << '\n';
  }
}
