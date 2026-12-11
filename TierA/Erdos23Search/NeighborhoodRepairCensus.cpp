// Compile with c++ -O3 -std=c++20 and pass one small-order graph6 catalogue.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;

struct Graph {
    std::vector<Mask> neighbors;
    int edges = 0;

    explicit Graph(const std::string& line) {
        if (line.empty()) throw std::runtime_error("empty graph6 record");
        int n = line[0] - 63;
        if (n < 1 || n > 30 || line.size() != 1U + (n * (n - 1) / 2 + 5) / 6)
            throw std::runtime_error("expected a graph6 record with 1 to 30 vertices");
        neighbors.resize(n);
        int pos = 0;
        for (int j = 0; j < n; ++j) {
            for (int i = 0; i < j; ++i, ++pos) {
                if ((line[1 + pos / 6] - 63) & (1 << (5 - pos % 6))) {
                    neighbors[i] |= Mask{1} << j;
                    neighbors[j] |= Mask{1} << i;
                    ++edges;
                }
            }
        }
    }

    // Bron-Kerbosch on the complement, choosing a pivot from todo or excluded.
    void independent(Mask selected, Mask todo, Mask excluded, std::vector<Mask>& sets) const {
        if (!(todo | excluded)) {
            sets.push_back(selected);
            return;
        }
        int pivot = std::countr_zero(todo | excluded);
        Mask candidates = todo & (neighbors[pivot] | (Mask{1} << pivot));
        while (candidates) {
            Mask bit = candidates & -candidates;
            Mask compatible = ~(bit | neighbors[std::countr_zero(bit)]);
            independent(selected | bit, todo & compatible, excluded & compatible, sets);
            candidates ^= bit;
            todo ^= bit;
            excluded |= bit;
        }
    }

    // Return the actual cut after flipping every strictly profitable vertex in S.
    // Independence guarantees that their gains add and each choice stays optimal on S.
    std::pair<Mask,int> repair(Mask cut, int loss, Mask s) const {
        Mask result = cut;
        while (s) {
            Mask bit = s & -s;
            Mask row = neighbors[std::countr_zero(bit)];
            int same = std::popcount(row & ((cut & bit) ? cut : ~cut));
            int gain = 2 * same - std::popcount(row);
            if (gain > 0) {
                result ^= bit;
                loss -= gain;
            }
            s ^= bit;
        }
        return {result,loss};
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("cannot open catalogue");
    int total = 0, middle = 0, rootPass = 0, oncePass = 0, twicePass = 0;
    std::string line;
    while (std::getline(input,line)) {
        Graph graph(line);
        ++total;
        int n = graph.neighbors.size(), m = graph.edges;
        if (!(2486*n*n < 20000*m && 20000*m < 3197*n*n)) continue;
        ++middle;
        const int threshold = n*n/25;
        std::vector<std::pair<Mask,int>> roots;
        bool passed = false;
        for (Mask cut : graph.neighbors) {
            int loss = m;
            for (Mask s = cut; s; s &= s-1) {
                auto row = graph.neighbors[std::countr_zero(s)];
                if (row & cut) throw std::runtime_error("triangle in catalogue");
                loss -= std::popcount(row);
            }
            passed |= loss <= threshold;
            roots.emplace_back(cut,loss);
        }
        if (passed) { ++rootPass; ++oncePass; ++twicePass; continue; }
        std::vector<Mask> sets;
        graph.independent(0,(Mask{1} << n)-1,0,sets);
        std::vector<std::pair<Mask,int>> candidates;
        for (auto [cut,loss] : roots) {
            for (Mask s : sets) {
                auto candidate = graph.repair(cut,loss,s);
                if (candidate.second <= threshold) { passed = true; break; }
                candidates.push_back(candidate);
            }
            if (passed) break;
        }
        if (passed) { ++oncePass; ++twicePass; continue; }
        std::sort(candidates.begin(),candidates.end());
        candidates.erase(std::unique(candidates.begin(),candidates.end()),candidates.end());
        for (auto [cut,loss] : candidates) {
            for (Mask s : sets) {
                if (graph.repair(cut,loss,s).second <= threshold) { passed = true; break; }
            }
            if (passed) break;
        }
        if (passed) ++twicePass;
        else if (middle - twicePass <= 5) std::cout << "unresolved " << total << " " << line << '\n';
    }
    std::cout << "total " << total << " middle " << middle << " root " << rootPass
              << " one " << oncePass << " two " << twicePass << '\n';
}
