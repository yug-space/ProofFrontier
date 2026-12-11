#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

using Mask = std::uint64_t;

class Search {
public:
  explicit Search(int order)
      : n(order), largest(order / 2), limit(order * order / 25),
        degree(largest + 1, 2), twice_preimages(largest + 1),
        twice(largest + 1) {
    if (order % 2 == 0) degree[largest] = 1;
    for (int a = 1; a <= largest; ++a) {
      int d = generator(2 * a);
      if (d != 0) {
        twice[a] = Mask{1} << d;
        twice_preimages[d] |= Mask{1} << a;
      }
    }

    // Each cyclic frequency gives a cut by taking half of the residues.
    for (int frequency = 1; frequency < n; ++frequency) {
      std::vector<int> loss(largest + 1);
      for (int a = 1; a <= largest; ++a) {
        int same = 0;
        for (int v = 0; v < n; ++v) {
          const bool here = frequency * v % n < (n + 1) / 2;
          const bool there = frequency * ((v + a) % n) % n < (n + 1) / 2;
          same += here == there;
        }
        loss[a] = same * degree[a] / 2;
      }
      cuts.push_back(std::move(loss));
    }
  }

  bool run() {
    Mask available = 0;
    for (int a = 1; a <= largest; ++a) {
      // Three copies of this generator would close a triangle.
      if (3 * a % n != 0) available |= Mask{1} << a;
    }
    enumerate(available, 0, 0);
    std::cout << n << " vertices: " << checked << " generator sets, "
              << harmonic << " harmonic-cut witnesses, "
              << unresolved << " unresolved" << std::endl;
    return unresolved == 0;
  }

private:
  int n;
  int largest;
  int limit;
  std::vector<int> degree;
  std::vector<Mask> twice_preimages;
  std::vector<Mask> twice;
  std::vector<std::vector<int>> cuts;
  std::uint64_t checked = 0, harmonic = 0, unresolved = 0;

  int generator(int residue) const {
    residue = std::abs(residue) % n;
    return std::min(residue, n - residue);
  }

  void enumerate(Mask available, Mask chosen, int valency) {
    if (10000 * valency >= 3197 * n) return;
    if (5000 * (valency + 2 * std::popcount(available)) <= 1243 * n) return;
    if (5000 * valency > 1243 * n) check(chosen);

    while (available) {
      int a = std::countr_zero(available);
      available &= available - 1;
      Mask forbidden = twice[a] | twice_preimages[a];
      for (Mask xs = chosen; xs; xs &= xs - 1) {
        int b = std::countr_zero(xs);
        // A triangle using a and b would require either ±(a+b) or ±(a−b).
        forbidden |= (Mask{1} << generator(a + b)) | (Mask{1} << generator(a - b));
      }
      enumerate(available & ~forbidden, chosen | (Mask{1} << a), valency + degree[a]);
    }
  }

  void check(Mask chosen) {
    ++checked;
    int best = n * n;
    for (const auto& losses : cuts) {
      int loss = 0;
      for (Mask xs = chosen; xs; xs &= xs - 1) loss += losses[std::countr_zero(xs)];
      if (loss <= limit) {
        ++harmonic;
        return;
      }
      best = std::min(best, loss);
    }

    ++unresolved;
    std::cout << "UNRESOLVED " << n << " generators";
    for (Mask xs = chosen; xs; xs &= xs - 1) std::cout << ' ' << std::countr_zero(xs);
    std::cout << ", best witnessed loss " << best << '\n';
  }
};

int main(int argc, char** argv) {
  int first = argc >= 2 ? std::atoi(argv[1]) : 13;
  int last = argc >= 3 ? std::atoi(argv[2]) : 100;
  if (first < 3 || last > 127 || first > last) return 1;
  bool covered = true;
  for (int n = first; n <= last; ++n) covered &= Search(n).run();
  return covered ? 0 : 1;
}
