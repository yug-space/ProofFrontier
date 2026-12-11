// Search maximal triangle-free graphs of order 25 for edge bipartization number > 25.
// Compile with c++ -O3 -std=c++20 maximal.cpp -o maximal.
// Usage: ./maximal SEED RESTARTS STEPS
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
constexpr int n = 25;
using Mask = std::uint32_t;
using Graph = std::array<Mask, n>;
using Edges = std::array<std::pair<int, int>, n * (n - 1) / 2>;
constexpr Mask full = (1u << n) - 1;

Mask bit(int i) { return 1u << i; }
int count(Mask m) { return std::popcount(m); }

void add(Graph& g, int i, int j) {
    g[i] |= bit(j);
    g[j] |= bit(i);
}

int edgeCount(const Graph& g) {
    int degrees = 0;
    for (auto neighbours : g) degrees += count(neighbours);
    return degrees / 2;
}

int maximumDegree(const Graph& g) {
    int degree = 0;
    for (auto neighbours : g) degree = std::max(degree, count(neighbours));
    return degree;
}

void checkGraph(const Graph& g, bool requireMaximal = true) {
    for (int i = 0; i < n; ++i) {
        if ((g[i] & bit(i)) || (g[i] & ~full)) throw std::logic_error("invalid vertex mask");
        for (int j = 0; j < i; ++j) {
            bool edge = g[i] & bit(j);
            if (edge != bool(g[j] & bit(i))) throw std::logic_error("asymmetric edge");
            bool common = g[i] & g[j];
            if (edge && common) throw std::logic_error("triangle");
            if (requireMaximal && !edge && !common) throw std::logic_error("not maximal");
        }
    }
}

std::string graph6(const Graph& g) {
    std::string out(1, char(63 + n));
    int chunk = 0, bits = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            chunk = 2 * chunk + bool(g[i] & bit(j));
            if (++bits == 6) {
                out += char(63 + chunk);
                chunk = bits = 0;
            }
        }
    }
    if (bits != 0) out += char(63 + (chunk << (6 - bits)));
    return out;
}

// Fisher-Yates with the standardized engine output gives reproducible search order.
// Uniform sampling over isomorphism classes is not required for this search.
void saturate(Graph& g, Edges& order, std::mt19937& rng) {
    for (int i = static_cast<int>(order.size()) - 1; i > 0; --i)
        std::swap(order[i], order[rng() % (i + 1)]);
    for (auto [i, j] : order)
        if (!(g[i] & bit(j)) && !(g[i] & g[j])) add(g, i, j);
}

Graph fiveCycle() {
    Graph g{};
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i)
            if ((j - i) % 5 == 1 || (j - i) % 5 == 4) add(g, i, j);
    return g;
}

void perturb(Graph& g, std::mt19937& rng) {
    int mode = rng() % 3;
    if (mode == 0) {
        // Resample the neighbourhoods of one to four vertices.
        int remove = 1 + rng() % 4;
        while (remove--) {
            int v = rng() % n;
            g[v] = 0;
            for (auto& neighbours : g) neighbours &= ~bit(v);
        }
    } else {
        // Remove individual edges (occasionally a larger fraction) before saturating again.
        int fraction = mode == 1 ? 3 + rng() % 8 : 10 + rng() % 30;
        for (int j = 1; j < n; ++j)
            for (int i = 0; i < j; ++i)
                if ((g[j] & bit(i)) && int(rng() % 100) < fraction) {
                    g[j] &= ~bit(i);
                    g[i] &= ~bit(j);
                }
    }
}

struct ExactCut {
    const Graph& g;
    int best;
    Mask witness{};

    explicit ExactCut(const Graph& graph) : g(graph), best(edgeCount(graph)) {}

    // partial counts edges within the two assigned colour classes.
    // Each unassigned vertex must also lose at least the lesser of its
    // two incident counts into the assigned classes. These edges are disjoint.
    void visit(Mask left, Mask right, Mask free, int partial) {
        if (partial >= best) return;
        if (!free) {
            best = partial;
            witness = left;
            return;
        }
        int bound = partial, priority = -1, vertex = -1, costLeft = 0, costRight = 0;
        for (Mask todo = free; todo; todo &= todo - 1) {
            int v = std::countr_zero(todo);
            int a = count(g[v] & left), b = count(g[v] & right);
            bound += std::min(a, b);
            if (bound >= best) return;
            int score = 32 * (a + b) + count(g[v]);
            if (score > priority) {
                priority = score;
                vertex = v;
                costLeft = a;
                costRight = b;
            }
        }
        Mask v = bit(vertex);
        auto putLeft = [&] { visit(left | v, right, free ^ v, partial + costLeft); };
        auto putRight = [&] { visit(left, right | v, free ^ v, partial + costRight); };
        if (costLeft < costRight) { putLeft(); putRight(); }
        else { putRight(); putLeft(); }
    }

    int solve() {
        visit(bit(0), 0, full ^ bit(0), 0);
        int twiceLoss = 0;
        for (int i = 0; i < n; ++i)
            twiceLoss += count(g[i] & ((witness & bit(i)) ? witness : ~witness));
        if (twiceLoss != 2 * best) throw std::logic_error("invalid cut witness");
        return best;
    }
};

// Independent exact evaluator for finalists: traverse every one of the 2^24
// complementary cut pairs, updating the crossing edge count after a single flip.
int grayLoss(const Graph& g) {
    Mask side = 0;
    int cut = 0, maximum = 0;
    for (Mask step = 1; step < bit(n - 1); ++step) {
        int v = std::countr_zero(step);
        int change = count(g[v]) - 2 * count(g[v] & side);
        cut += (side & bit(v)) ? -change : change;
        side ^= bit(v);
        maximum = std::max(maximum, cut);
    }
    return edgeCount(g) - maximum;
}

struct Record {
    int loss = -1;
    Graph graph{};

    void consider(const Graph& g, int value) {
        if (value > loss) { loss = value; graph = g; }
    }
    void report(const char* label) const {
        if (loss < 0) return;
        if (grayLoss(graph) != loss) throw std::logic_error("independent cut check disagrees");
        std::cout << label << " loss=" << loss << " edges=" << edgeCount(graph)
                  << " max_degree=" << maximumDegree(graph) << " graph6=" << graph6(graph) << '\n';
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "--cut") {
        std::string record = argv[2];
        if (record.size() != 51 || record.front() != 'X') return 2;
        Graph g{};
        int pos = 0;
        for (int j = 1; j < n; ++j) for (int i = 0; i < j; ++i, ++pos) {
            int chunk = static_cast<unsigned char>(record[1 + pos / 6]) - 63;
            if (chunk < 0 || chunk >= 64) return 2;
            if ((chunk >> (5 - pos % 6)) & 1) add(g, i, j);
        }
        checkGraph(g, false);
        ExactCut exact(g);
        int loss = exact.solve();
        std::cout << loss << " " << exact.witness << '\n';
        return 0;
    }
    if (argc != 4) { std::cerr << "usage: maximal SEED RESTARTS STEPS\n"; return 2; }
    auto seed = std::stoul(argv[1]);
    int restarts = std::stoi(argv[2]), steps = std::stoi(argv[3]);
    if (restarts <= 0 || steps <= 0) return 2;
    std::mt19937 rng(seed);
    Edges order;
    int p = 0;
    for (int j = 1; j < n; ++j) for (int i = 0; i < j; ++i) order[p++] = {i, j};
    std::set<Graph> seen;
    Record overall, band;
    std::size_t inBand = 0;
    for (int r = 0; r < restarts; ++r) {
        Graph current = r % 2 == 0 ? fiveCycle() : Graph{};
        saturate(current, order, rng);
        int score = -1;
        for (int s = 0; s < steps; ++s) {
            Graph candidate = current;
            if (s) { perturb(candidate, rng); saturate(candidate, order, rng); }
            if (!seen.insert(candidate).second) continue;
            checkGraph(candidate);
            int loss = ExactCut(candidate).solve();
            if (loss > 25) {
                Record hit;
                hit.consider(candidate, loss);
                hit.report("COUNTEREXAMPLE");
                return 1;
            }
            overall.consider(candidate, loss);
            int edges = edgeCount(candidate);
            if (edges >= 61 && edges <= 116 && maximumDegree(candidate) <= 11) {
                ++inBand;
                band.consider(candidate, loss);
            }
            if (loss >= score || rng() % 100 < 12) { current = candidate; score = loss; }
        }
    }
    std::cout << "seed=" << seed << " restarts=" << restarts << " steps=" << steps
              << " distinct_labelled=" << seen.size() << " edge_degree_band=" << inBand << '\n';
    overall.report("overall");
    band.report("edge_degree_band");
}
