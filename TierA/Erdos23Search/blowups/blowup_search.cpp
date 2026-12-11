// Compile: c++ -O3 -std=c++17 blowup_search.cpp -o blowup_search
// Each vertex of a base graph is replaced by an independent class of its weight.
// In an optimal cut each class can be moved to its less costly side in turn:
// its vertices have equal outside neighborhoods, and no internal edges.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Weights = std::array<int, 16>;
struct Edge {
    int u, v;
};
struct Graph {
    std::string name;
    int n;
    std::vector<Edge> edges;
};

Graph mobius() {
    Graph g{"Mobius8", 8, {}};
    for (int i = 0; i < 8; ++i)
        g.edges.push_back({i, (i + 1) % 8});
    for (int i = 0; i < 4; ++i)
        g.edges.push_back({i, i + 4});
    return g;
}
Graph petersen() {
    Graph g{"Petersen", 10, {}};
    std::vector<unsigned> pairs;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            pairs.push_back((1u << i) | (1u << j));
    for (int i = 0; i < 10; ++i)
        for (int j = i + 1; j < 10; ++j)
            if (!(pairs[i] & pairs[j]))
                g.edges.push_back({i, j});
    return g;
}
Graph groetzsch() {
    Graph g{"Groetzsch", 11, {}};
    for (int i = 0; i < 5; ++i) {
        int j = (i + 1) % 5;
        g.edges.push_back({i, j});
        g.edges.push_back({i + 5, j});
        g.edges.push_back({i, j + 5});
        g.edges.push_back({i + 5, 10});
    }
    return g;
}
Graph clebsch() {
    Graph g{"Clebsch", 16, {}};
    for (int i = 0; i < 16; ++i)
        for (int d : {1, 2, 4, 8, 15})
            if (i < (i ^ d))
                g.edges.push_back({i, i ^ d});
    return g;
}
struct Record {
    int score = -1;
    Weights weights{};
};

struct Search {
    Graph graph;
    std::vector<std::vector<Edge>> cuts;
    Record all, positive;
    uint64_t tested = 0, tested_positive = 0;
    Weights weights{};

    explicit Search(Graph g) : graph(std::move(g)) {
        bool adj[16][16]{};
        for (auto [u, v] : graph.edges) {
            if (u == v || adj[u][v])
                throw std::runtime_error("invalid base");
            adj[u][v] = adj[v][u] = true;
        }
        for (int i = 0; i < graph.n; ++i)
            for (int j = 0; j < i; ++j)
                for (int k = 0; k < j; ++k)
                    if (adj[i][j] && adj[i][k] && adj[j][k])
                        throw std::runtime_error("triangle in base");
        // Fix the last vertex's color. Every partition then occurs once.
        for (unsigned s = 0; s < (1u << (graph.n - 1)); ++s) {
            std::vector<Edge> monochromatic;
            for (auto e : graph.edges)
                if (((s >> e.u) & 1) == ((s >> e.v) & 1))
                    monochromatic.push_back(e);
            cuts.push_back(std::move(monochromatic));
        }
        std::stable_sort(cuts.begin(), cuts.end(),
                         [](const auto &a, const auto &b) { return a.size() < b.size(); });
    }
    // If a cut has cost <= incumbent, this allocation cannot set a new record.
    // Otherwise take the exact minimum over every base cut.
    int score_or_upper_bound(int incumbent) const {
        int best = 1000;
        for (const auto &cut : cuts) {
            int cost = 0;
            for (auto [u, v] : cut)
                cost += weights[u] * weights[v];
            best = std::min(best, cost);
            if (best <= incumbent)
                break;
        }
        return best;
    }
    void visit(bool full) {
        ++tested;
        if (full)
            ++tested_positive;
        int incumbent = full ? positive.score : all.score;
        int score = score_or_upper_bound(incumbent);
        if (full && score > positive.score)
            positive = {score, weights};
        if (score > all.score)
            all = {score, weights};
    }
    void compositions(int i, int left, int minimum, bool full) {
        if (i == graph.n - 1) {
            weights[i] = left;
            visit(full && left > 0);
            return;
        }
        for (int v = minimum; v <= left - (graph.n - i - 1) * minimum; ++v) {
            weights[i] = v;
            compositions(i + 1, left - v, minimum, full && v > 0);
        }
    }
    void print_record(const std::string &label, const Record &record) {
        if (record.score < 0)
            return;
        weights = record.weights;
        if (score_or_upper_bound(-1) != record.score)
            throw std::runtime_error("record mismatch");
        std::cout << " " << label << "=" << record.score << " weights=";
        for (int i = 0; i < graph.n; ++i)
            std::cout << (i ? "," : "") << weights[i];
        std::cout << "\n";
    }
    void report() {
        std::cout << graph.name << " tested=" << tested << " all_positive=" << tested_positive
                  << "\n";
        print_record("all_max", all);
        print_record("positive_max", positive);
        std::cout << std::flush;
    }
};
uint64_t choose(int n, int k) {
    uint64_t r = 1;
    for (int i = 1; i <= k; ++i)
        r = r * (n - i + 1) / i;
    return r;
}
// The Cayley graph on F_2^4 with directions {1,2,4,8,15} admits all
// translations and every permutation of those five directions. We partition
// the 65,535 nonempty supports using explicit adjacency-checked permutations.
using Permutation = std::array<int, 16>;
std::vector<Permutation> clebsch_generators(const Graph &graph) {
    std::vector<Permutation> generators;
    for (int d : {1, 2, 4, 8}) {
        Permutation perm{};
        for (int v = 0; v < 16; ++v)
            perm[v] = v ^ d;
        generators.push_back(perm);
    }
    for (int a = 0; a < 4; ++a) {
        std::array<int, 5> directions = {1, 2, 4, 8, 15};
        std::swap(directions[a], directions[a + 1]);
        Permutation perm{};
        for (int v = 0; v < 16; ++v)
            for (int i = 0; i < 4; ++i)
                if ((v >> i) & 1)
                    perm[v] ^= directions[i];
        generators.push_back(perm);
    }
    bool adj[16][16]{};
    for (auto [u, v] : graph.edges)
        adj[u][v] = adj[v][u] = true;
    for (const auto &perm : generators) {
        std::set<int> image(perm.begin(), perm.end());
        if (image.size() != 16)
            throw std::runtime_error("permutation not bijective");
        for (int u = 0; u < 16; ++u)
            for (int v = 0; v < 16; ++v)
                if (adj[u][v] != adj[perm[u]][perm[v]])
                    throw std::runtime_error("failed adjacency check");
    }
    return generators;
}
void support_compositions(Search &s, const std::vector<int> &support, size_t i, int left) {
    int v = support[i];
    if (i + 1 == support.size()) {
        s.weights[v] = left;
        s.visit(support.size() == 16);
        return;
    }
    int remaining = static_cast<int>(support.size() - i - 1);
    for (int w = 1; w <= left - remaining; ++w) {
        s.weights[v] = w;
        support_compositions(s, support, i + 1, left - w);
    }
}
void exhaustive_clebsch() {
    Search s(clebsch());
    auto generators = clebsch_generators(s.graph);
    std::array<bool, 65536> seen{};
    uint64_t covered = 0, total_supports = 0, orbits = 0;
    for (unsigned start = 1; start < 65536; ++start) {
        if (seen[start])
            continue;
        std::vector<unsigned> orbit{start};
        seen[start] = true;
        for (size_t i = 0; i < orbit.size(); ++i) {
            for (const auto &perm : generators) {
                unsigned image = 0;
                for (int v = 0; v < 16; ++v)
                    if ((orbit[i] >> v) & 1)
                        image |= (1u << perm[v]);
                if (!seen[image]) {
                    seen[image] = true;
                    orbit.push_back(image);
                }
            }
        }
        ++orbits;
        total_supports += orbit.size();
        std::vector<int> support;
        for (int v = 0; v < 16; ++v)
            if ((start >> v) & 1)
                support.push_back(v);
        s.weights.fill(0);
        auto before = s.tested;
        support_compositions(s, support, 0, 25);
        auto count = s.tested - before;
        if (count != choose(24, support.size() - 1))
            throw std::runtime_error("support count");
        covered += count * orbit.size();
    }
    if (covered != choose(40, 15) || total_supports != 65535)
        throw std::runtime_error("exhaustive coverage");
    std::cout << "Clebsch support_orbits=" << orbits << " nonempty_supports=" << total_supports
              << " labeled_allocations_covered=" << covered << "\n";
    s.report();
}

// Input is one graph6 string per line. A census line is emitted for every
// edge-maximal triangle-free base. We count all labeled class sizes on the
// chosen representative, even when an automorphism exchanges two allocations.
Graph decode_graph6(const std::string &line) {
    if (line.empty())
        throw std::runtime_error("empty graph6 record");
    int n = static_cast<unsigned char>(line[0]) - 63;
    if (n < 1 || n > 16 || line.size() != 1u + (n * (n - 1) / 2 + 5) / 6)
        throw std::runtime_error("graph6 size");
    Graph g{line, n, {}};
    int p = 0;
    for (int v = 1; v < n; ++v)
        for (int u = 0; u < v; ++u, ++p) {
            int bits = static_cast<unsigned char>(line[1 + p / 6]) - 63;
            if (bits < 0 || bits > 63)
                throw std::runtime_error("graph6 byte");
            if (bits & (1 << (5 - p % 6)))
                g.edges.push_back({u, v});
        }
    return g;
}
bool maximal_triangle_free(const Graph &g) {
    std::array<unsigned, 16> adj{};
    for (auto [u, v] : g.edges) {
        adj[u] |= 1u << v;
        adj[v] |= 1u << u;
    }
    bool maximal = true;
    for (int u = 0; u < g.n; ++u)
        for (int v = 0; v < u; ++v) {
            bool common = (adj[u] & adj[v]) != 0;
            if (adj[u] & (1u << v)) {
                if (common)
                    throw std::runtime_error("source contains triangle");
            } else if (!common)
                maximal = false;
        }
    return maximal;
}
void census() {
    uint64_t inputs = 0, kept = 0, allocations = 0;
    std::string line;
    int order = 0, maximum = -1;
    while (std::getline(std::cin, line)) {
        Graph g = decode_graph6(line);
        if (order && g.n != order)
            throw std::runtime_error("mixed census orders");
        order = g.n;
        ++inputs;
        if (!maximal_triangle_free(g))
            continue;
        ++kept;
        Search s(g);
        s.compositions(0, 25, 1, true);
        if (s.tested != choose(24, g.n - 1))
            throw std::runtime_error("allocation count");
        allocations += s.tested;
        maximum = std::max(maximum, s.all.score);
        // Recheck the attaining vector, scanning EVERY cut with no early exit.
        s.weights = s.all.weights;
        if (s.score_or_upper_bound(-1) != s.all.score)
            throw std::runtime_error("census maximum");
        std::cout << line << '\t' << s.all.score << '\t';
        for (int i = 0; i < g.n; ++i)
            std::cout << (i ? "," : "") << s.weights[i];
        std::cout << '\n';
    }
    if (!inputs)
        throw std::runtime_error("no input");
    std::cerr << "order=" << order << " triangle_free_bases=" << inputs
              << " maximal_bases=" << kept << " positive_allocations=" << allocations
              << " max_beta=" << maximum << "\n";
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::string name = argv[1];
    if (name == "census") {
        census();
        return 0;
    }
    if (name == "ClebschAll") {
        exhaustive_clebsch();
        return 0;
    }
    std::vector<Graph> bases = {mobius(), petersen(), groetzsch(), clebsch()};
    for (auto &g : bases)
        if (g.name == name) {
            Search s(g);
            int minimum = (name == "Clebsch");
            s.compositions(0, 25, minimum, true);
            uint64_t expected = choose(25 - g.n * minimum + g.n - 1, g.n - 1);
            if (s.tested != expected || s.tested_positive != choose(24, g.n - 1))
                throw std::runtime_error("composition count");
            s.report();
            return 0;
        }
    return 2;
}
