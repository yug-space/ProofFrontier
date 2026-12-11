// Exact optimum on integer blow-ups of the D17 template. Input lines give
// an incumbent cut mask and 34 nonnegative class sizes; output is the minimum loss followed by a cut.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>

namespace {
constexpr int n = 34;
constexpr int r = 17;
using Weight = std::int64_t;
using Mask = std::uint64_t;
using Weights = std::array<Weight, n>;
Mask bit(int i) { return Mask{1} << i; }

struct Solver {
  std::array<Mask, n> adj{};
  std::array<Weights, n> edge{};
  Weights left{}, right{}, degree{};
  Mask free = 0, best_cut = 0;
  Weight best = 0;
  Solver(const Weights &w) {
    for (int v = 0; v < n; ++v)
      if (w[v])
        free |= bit(v);
    for (int u = 0; u < n; ++u)
      for (int v = 0; v < u; ++v) {
        int i = u % r, j = v % r;
        bool joined = (u / r == v / r) ? (3264 >> ((i - j + r) % r)) & 1
                                       : (313 >> ((i - j + r) % r)) & 1;
        if (joined && w[u] && w[v]) {
          Weight cost = w[u] * w[v];
          edge[u][v] = edge[v][u] = cost;
          adj[u] |= bit(v);
          adj[v] |= bit(u);
          degree[u] += cost;
          degree[v] += cost;
          best += cost;
        }
      }
  }
  Weight cost(Mask cut) const {
    Weight result = 0;
    for (int u = 0; u < n; ++u)
      for (int v = 0; v < u; ++v)
        if (!((cut >> u ^ cut >> v) & 1))
          result += edge[u][v];
    return result;
  }
  void visit(Mask todo, Mask chosen, Weight paid) {
    if (paid >= best)
      return;
    if (!todo) {
      best = paid;
      best_cut = chosen;
      return;
    }
    Weight bound = paid, priority = -1;
    int pivot = -1;
    for (Mask q = todo; q; q &= q - 1) {
      int v = std::countr_zero(q);
      bound += std::min(left[v], right[v]);
      if (bound >= best)
        return;
      Weight score = 4 * (left[v] + right[v]) + degree[v];
      if (score > priority) {
        priority = score;
        pivot = v;
      }
    }
    Mask b = bit(pivot), adjacent = adj[pivot] & todo;
    auto try_colour = [&](bool is_left) {
      Weights &costs = is_left ? left : right;
      Weight increment = costs[pivot];
      for (Mask q = adjacent; q; q &= q - 1) {
        int v = std::countr_zero(q);
        costs[v] += edge[pivot][v];
      }
      visit(todo ^ b, chosen | (is_left ? b : 0), paid + increment);
      for (Mask q = adjacent; q; q &= q - 1) {
        int v = std::countr_zero(q);
        costs[v] -= edge[pivot][v];
      }
    };
    bool first = left[pivot] <= right[pivot];
    try_colour(first);
    if (todo != free)
      try_colour(!first);
  }
  void solve(Mask initial) {
    for (Mask offered : {initial, Mask{16108093951}, Mask{131071}}) {
      Weight c = cost(offered);
      if (c < best) {
        best = c;
        best_cut = offered;
      }
    }
    visit(free, 0, 0);
    if (cost(best_cut) != best)
      throw std::logic_error("cut loss mismatch");
  }
};
} // namespace

int main() {
  Mask incumbent;
  while (std::cin >> incumbent) {
    Weights w{};
    Weight total = 0;
    for (auto &x : w) {
      if (!(std::cin >> x) || x < 0 || x > 1000000)
        return 2;
      total += x;
    }
    if (!total || total > 1000000)
      return 2;
    Solver solver(w);
    solver.solve(incumbent);
    std::cout << solver.best << ' ' << solver.best_cut << std::endl;
  }
}
