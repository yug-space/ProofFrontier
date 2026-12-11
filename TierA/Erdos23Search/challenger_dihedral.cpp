// Enumerate the open-band triangle-free Cayley graphs on the dihedral group of
// order 2r. A is a symmetric set of nonzero rotations; B is the set of
// reflections.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
Mask bit(int v) { return Mask{1} << v; }

struct Graph {
  std::vector<Mask> nbr;
  int edges = 0;
  Graph(int r, Mask A, Mask B) : nbr(2 * r) {
    auto edge = [&](int u, int v) {
      nbr[u] |= bit(v);
      nbr[v] |= bit(u);
    };
    for (int i = 0; i < r; ++i)
      for (int t = 0; t < r; ++t) {
        int j = (i + t) % r;
        if (A & bit(t)) {
          edge(i, j);
          edge(i + r, j + r);
        }
        if (B & bit(t))
          edge(i, j + r);
      }
    int expected = std::popcount(A) + std::popcount(B);
    for (int u = 0; u < 2 * r; ++u) {
      if (std::popcount(nbr[u]) != expected || (nbr[u] & bit(u)))
        throw std::logic_error("degree or loop mismatch");
      for (Mask xs = nbr[u]; xs; xs &= xs - 1)
        if (nbr[u] & nbr[std::countr_zero(xs)])
          throw std::logic_error("triangle generated");
    }
    edges = r * expected;
  }
  int loss(Mask side) const {
    int twice = 0;
    for (int u = 0; u < static_cast<int>(nbr.size()); ++u)
      twice += std::popcount(nbr[u] & ((side & bit(u)) ? side : ~side));
    return twice / 2;
  }
  bool maximal() const {
    for (int u = 0; u < static_cast<int>(nbr.size()); ++u)
      for (int v = 0; v < u; ++v)
        if (!(nbr[u] & bit(v)) && !(nbr[u] & nbr[v]))
          return false;
    return true;
  }
};

struct ExactCut {
  const Graph &g;
  int best;
  Mask witness;
  explicit ExactCut(const Graph &graph) : g(graph), best(g.edges), witness(0) {}
  void offer(Mask side) {
    const int loss = g.loss(side);
    if (loss < best) {
      best = loss;
      witness = side;
    }
  }
  void branch(Mask left, Mask right, Mask free, int inside) {
    if (inside >= best)
      return;
    if (!free) {
      best = inside;
      witness = left;
      return;
    }
    int bound = inside, choice = -1, top = -1, cost_l = 0, cost_r = 0;
    for (Mask xs = free; xs; xs &= xs - 1) {
      int v = std::countr_zero(xs);
      int l = std::popcount(g.nbr[v] & left),
          r = std::popcount(g.nbr[v] & right);
      bound += std::min(l, r);
      if (bound >= best)
        return;
      int priority = 64 * (l + r) + std::abs(l - r);
      if (priority > top) {
        top = priority;
        choice = v;
        cost_l = l;
        cost_r = r;
      }
    }
    Mask b = bit(choice);
    auto to_left = [&] { branch(left | b, right, free ^ b, inside + cost_l); };
    auto to_right = [&] { branch(left, right | b, free ^ b, inside + cost_r); };
    if (cost_l <= cost_r) {
      to_left();
      to_right();
    } else {
      to_right();
      to_left();
    }
  }
  void solve(int r) {
    offer(bit(r) - 1);
    for (int k = 1; k < r && best; ++k) {
      Mask word = 0;
      for (int i = 0; i < r; ++i)
        if ((i * k) % r < (r + 1) / 2)
          word |= bit(i);
      Mask lo = bit(r) - 1;
      for (int t = 0; t < r; ++t) {
        Mask shifted = ((word << t) | (word >> (r - t))) & lo;
        offer(word | shifted << r);
        offer(word | ((~shifted) & lo) << r);
      }
    }
    branch(1, 0, bit(2 * r) - 2, 0);
    if (g.loss(witness) != best)
      throw std::logic_error("wrong cut");
  }
};

struct Record {
  int loss = -1;
  Mask A = 0, B = 0, cut = 0;
  bool max_tf = false;
  void update(int val, Mask a, Mask b, Mask side, bool maximal) {
    if (val > loss) {
      loss = val;
      A = a;
      B = b;
      cut = side;
      max_tf = maximal;
    }
  }
};

void census(int r, bool list_maximal) {
  if (r < 3 || r > 25)
    throw std::invalid_argument("expected 3 <= r <= 25");
  Mask full = bit(r) - 1;
  std::vector<bool> seen(bit(r));
  Record best, best_maximal;
  Mask representatives = 0, sets = 0, maximal_sets = 0;
  for (Mask B = 0; B <= full; ++B) {
    if (seen[B])
      continue;
    int orbit = 0;
    for (int u = 1; u < r; ++u)
      if (std::gcd(u, r) == 1) {
        Mask perm = 0;
        for (Mask x = B; x; x &= x - 1)
          perm |= bit((std::countr_zero(x) * u) % r);
        for (int s = 0; s < r; ++s) {
          Mask image = ((perm << s) | (perm >> (r - s))) & full;
          if (!seen[image]) {
            seen[image] = true;
            ++orbit;
          }
        }
      }
    int b = std::popcount(B);
    if (10000 * b >= 3197 * (2 * r))
      continue;
    Mask differences = 0;
    for (Mask x = B; x; x &= x - 1) {
      int s = std::countr_zero(x);
      differences |= ((B >> s) | (B << (r - s))) & full;
    }
    std::vector<Mask> pairs;
    for (int t = 1; t <= r / 2; ++t)
      if (!(differences & bit(t)))
        pairs.push_back(bit(t) | bit(r - t));
    for (Mask selected = 0; selected < bit(pairs.size()); ++selected) {
      Mask A = 0;
      for (Mask x = selected; x; x &= x - 1)
        A |= pairs[std::countr_zero(x)];
      int degree = b + std::popcount(A);
      if (5000 * degree <= 1243 * (2 * r) || 10000 * degree >= 3197 * (2 * r))
        continue;
      bool triangle = false;
      for (Mask x = A; x; x &= x - 1) {
        int a = std::countr_zero(x);
        if (A & (((A << a) | (A >> (r - a))) & full)) {
          triangle = true;
          break;
        }
      }
      if (triangle)
        continue;
      Graph graph(r, A, B);
      ExactCut exact(graph);
      exact.solve(r);
      bool maximal = graph.maximal();
      ++representatives;
      sets += orbit;
      if (maximal)
        maximal_sets += orbit;
      if (maximal && list_maximal)
        std::cout << "graph " << r << " " << A << " " << B << " " << exact.best
                  << " " << exact.witness << "\n";
      best.update(exact.best, A, B, exact.witness, maximal);
      if (maximal)
        best_maximal.update(exact.best, A, B, exact.witness, true);
    }
  }
  std::cout << "r=" << r << " labelled=" << sets
            << " evaluated=" << representatives << " maximal=" << maximal_sets;
  auto output = [](const char *label, const Record &rec) {
    std::cout << " " << label << "=" << rec.loss << " A=" << rec.A
              << " B=" << rec.B << " cut=" << rec.cut
              << " maximal=" << rec.max_tf;
  };
  output("worst", best);
  output("maximalWorst", best_maximal);
  std::cout << std::endl;
}

int main(int argc, char **argv) {
  bool list_maximal = argc == 4 && std::string(argv[3]) == "--list-maximal";
  if (argc != 3 && !list_maximal)
    return 2;
  for (int r = std::stoi(argv[1]); r <= std::stoi(argv[2]); ++r)
    census(r, list_maximal);
}
