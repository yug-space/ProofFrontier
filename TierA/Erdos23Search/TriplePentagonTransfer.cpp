// Extract the coordinatewise minimal affine cut costs for the two exceptional
// vertices of every marked triple. Input uses the TriplePentagonSupports edge format.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int vertices = 15;
constexpr int width = vertices + 1;
using Cost = std::array<int, 3>;
using Row = std::vector<Cost>;

struct Record {
  std::array<int, 2> occurrences{};
  std::array<std::array<int, 3>, 2> witness{};
};

std::vector<int> cuts() {
  std::vector<int> tile;
  for (int c = 0; c < 32; ++c) {
    int rotated = ((c << 1) & 31) | (c >> 4);
    if (std::popcount(static_cast<unsigned>(c ^ rotated)) == 4)
      tile.push_back(c);
  }
  std::vector<int> result;
  for (int a : tile)
    for (int b : tile)
      for (int c : tile)
        if ((c & 16) == 0)
          result.push_back(a | (b << 5) | (c << 10));
  if (result.size() != 500) throw std::logic_error("expected 500 alternating cuts");
  return result;
}

bool tile_edge(int u, int v) {
  return u / 5 == v / 5 && (v - u == 1 || v - u == 4);
}

int main(int argc, char **argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  bool adjacent = mode == "--adjacent" || mode == "--adjacent-select";
  bool select = argc == 3 && (mode == "--select" || mode == "--adjacent-select");
  if (!(argc == 1 || (argc == 2 && mode == "--adjacent") || select))
    throw std::runtime_error("expected --adjacent, --select file or --adjacent-select file");
  std::set<Row> selected;
  if (select) {
    std::ifstream in(argv[2]);
    int size;
    if (!in) throw std::runtime_error("cannot read frontiers");
    while (in >> size) {
      Row row(size);
      for (auto &c : row)
        if (!(in >> c[0] >> c[1] >> c[2])) throw std::runtime_error("invalid frontier");
      selected.insert(row);
    }
  }
  auto masks = cuts();
  std::map<Row, Record> rows;
  int edges, graph = 0;
  while (std::cin >> edges) {
    ++graph;
    if (edges < 15 || edges > 56) throw std::runtime_error("bad edge count");
    std::array<unsigned, vertices> adj{};
    for (int i = 0; i < edges; ++i) {
      int u, v;
      if (!(std::cin >> u >> v) || u < 0 || u >= v || v >= vertices || (adj[u] >> v & 1u))
        throw std::runtime_error("invalid edge");
      adj[u] |= 1u << v;
      adj[v] |= 1u << u;
    }
    for (int u = 0; u < vertices; ++u)
      for (int v = u + 1; v < vertices; ++v) {
        bool present = (adj[u] >> v) & 1u;
        if ((u / 5 == v / 5 && present != tile_edge(u, v)) ||
            (present && (adj[u] & adj[v])))
          throw std::runtime_error("invalid marked triangle-free template");
      }
    std::array<std::array<int, vertices>, 500> incidence{};
    std::array<int, 500> losses{};
    for (unsigned j = 0; j < masks.size(); ++j) {
      unsigned mask = masks[j];
      int ordered = 0;
      for (int u = 0; u < vertices; ++u) {
        unsigned same_side = (mask >> u & 1u) ? mask : ~mask;
        incidence[j][u] = std::popcount(adj[u] & same_side);
        ordered += incidence[j][u];
      }
      losses[j] = ordered / 2;
    }
    for (int u = 0; u < vertices; ++u)
      for (int v = u + 1; v < vertices; ++v) {
        bool cycle = tile_edge(u, v);
        int erase = (adj[u] >> v) & 1u;
        if (adjacent ? !erase : cycle) continue;
        int group = adjacent ? static_cast<int>(cycle) : erase;
        std::array<int, width * width> grid;
        grid.fill(100);
        int max_u = std::popcount(adj[u]) - erase, max_v = std::popcount(adj[v]) - erase;
        for (unsigned j = 0; j < masks.size(); ++j) {
          int shared = erase && ((masks[j] >> u ^ masks[j] >> v) & 1) == 0;
          if (adjacent && shared) continue;
          int b = incidence[j][u] - shared, c = incidence[j][v] - shared;
          int a = losses[j] - b - c - shared;
          int &cost = grid[b * width + c];
          cost = std::min(cost, a);
        }
        Row row;
        for (int b = 0; b <= max_u; ++b)
          for (int c = 0; c <= max_v; ++c) {
            int &value = grid[b * width + c];
            int previous = 100;
            if (b > 0) previous = std::min(previous, grid[(b - 1) * width + c]);
            if (c > 0) previous = std::min(previous, grid[b * width + c - 1]);
            if (value < previous) row.push_back({value, b, c});
            value = std::min(previous, value);
          }
        if (select) {
          if (selected.contains(row))
            std::cout << graph << ' ' << u << ' ' << v << ' ' << group << '\n';
          continue;
        }
        auto &r = rows[row];
        if (!r.occurrences[group]++) r.witness[group] = {graph, u, v};
      }
  }
  if (!std::cin.eof()) throw std::runtime_error("invalid input");
  for (const auto &[row, r] : rows) {
    for (int e = 0; e < 2; ++e) {
      std::cout << r.occurrences[e] << ' ';
      for (int x : r.witness[e]) std::cout << x << ' ';
    }
    std::cout << row.size();
    for (const auto &cost : row)
      for (int x : cost) std::cout << ' ' << x;
    std::cout << '\n';
  }
}
