// Read the graph6 Ramsey(3,8;27) census from stdin.
// Compute the exact worst bipartization number for the parents and their 25-vertex deletions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>

namespace {
constexpr int order = 27;
using Mask = std::uint32_t;
constexpr Mask full = (1u << order) - 1;
using Graph = std::array<Mask, order>;

Graph read_graph(const std::string& line) {
    if (line.size() != 60 || line[0] != 63 + order)
        throw std::invalid_argument("expected short graph6 at order 27");
    Graph graph{};
    unsigned k = 0;
    for (int v = 1; v < order; ++v) {
        for (int u = 0; u < v; ++u, ++k) {
            int chunk = line[1 + k / 6] - 63;
            if (chunk < 0 || chunk > 63) throw std::invalid_argument("bad graph6 digit");
            if ((chunk >> (5 - k % 6)) & 1) {
                graph[u] |= 1u << v;
                graph[v] |= 1u << u;
            }
        }
    }
    if ((line.back() - 63) & 7) throw std::invalid_argument("bad graph6 padding");
    for (int v = 1; v < order; ++v)
        for (int u = 0; u < v; ++u)
            if ((graph[u] & (1u << v)) && (graph[u] & graph[v]))
                throw std::invalid_argument("triangle");
    return graph;
}

// Improve the cut until every single-vertex flip has nonnegative cost.
// Only a direct recount of the resulting witness can certify a graph.
Mask improve(const Graph& graph, Mask vertices, Mask side) {
    bool changed;
    do {
        changed = false;
        for (int u = 0; u < order; ++u) {
            if (!(vertices & (1u << u))) continue;
            Mask neighbours = graph[u] & vertices;
            Mask same = ((side >> u) & 1) ? side : ~side;
            if (2 * std::popcount(neighbours & same) > std::popcount(neighbours)) {
                side ^= 1u << u;
                changed = true;
            }
        }
    } while (changed);
    return side;
}

int cost(const Graph& graph, Mask vertices, Mask side) {
    int loss = 0;
    for (int v = 1; v < order; ++v) {
        if (!(vertices & (1u << v))) continue;
        Mask same = ((side >> v) & 1) ? side : ~side;
        loss += std::popcount(graph[v] & vertices & same & ((1u << v) - 1));
    }
    return loss;
}

// Bound a partial assignment by its current loss and the least loss each
// free vertex must incur against the assigned vertices.
void minimize(const Graph& graph, Mask free, Mask left, Mask right, int loss, int& best) {
    if (!free) {
        best = std::min(best, loss);
        return;
    }
    int lower = loss, priority = -1, chosen = 0, l = 0, r = 0;
    for (Mask remaining = free; remaining; remaining &= remaining - 1) {
        int v = std::countr_zero(remaining);
        int a = std::popcount(graph[v] & left), b = std::popcount(graph[v] & right);
        lower += std::min(a, b);
        int score = 32 * std::abs(a - b) + a + b;
        if (score > priority) {
            priority = score;
            chosen = v;
            l = a;
            r = b;
        }
    }
    if (lower >= best) return;
    Mask vertex = 1u << chosen;
    if (l > r) {
        std::swap(left, right);
        std::swap(l, r);
    }
    minimize(graph, free ^ vertex, left | vertex, right, loss + l, best);
    minimize(graph, free ^ vertex, left, right | vertex, loss + r, best);
}

// Independent check of the extremal witness by visiting every cut up to complement.
int exhaustive(const Graph& graph, Mask vertices) {
    std::array<int, order> labels{};
    int n = 0;
    for (int v = 0; v < order; ++v)
        if (vertices & (1u << v)) labels[n++] = v;
    Mask side = 0;
    int loss = cost(graph, vertices, side), best = loss;
    for (unsigned step = 1; step < (1u << (n - 1)); ++step) {
        int v = labels[std::countr_zero(step)];
        Mask same = ((side >> v) & 1) ? side : ~side;
        loss += std::popcount(graph[v] & vertices) - 2 * std::popcount(graph[v] & vertices & same);
        side ^= 1u << v;
        best = std::min(best, loss);
    }
    return best;
}
}

int main() {
    std::mt19937 rng(230027);
    std::string line, witness, child_witness;
    Mask child_record_vertices = 0;
    unsigned parents = 0, exact = 0;
    int maximum = -1, child_maximum = -1;
    unsigned child_exact = 0;
    while (std::getline(std::cin, line)) {
        Graph graph = read_graph(line);
        ++parents;
        int upper = 351;
        Mask best_side = 0;
        for (int t = 0; t < 32 && upper > maximum; ++t) {
            Mask side = improve(graph, full, rng() & full);
            int current = cost(graph, full, side);
            if (current < upper) {
                upper = current;
                best_side = side;
            }
        }
        if (upper > maximum) {
            ++exact;
            minimize(graph, full ^ 1u, 1u, 0u, 0, upper);
            if (upper > maximum) {
                maximum = upper;
                witness = line;
            }
        }
        int host_loss = cost(graph, full, best_side);
        std::array<int, order> mono{};
        for (int v = 0; v < order; ++v) {
            Mask same = ((best_side >> v) & 1) ? best_side : ~best_side;
            mono[v] = std::popcount(graph[v] & same);
        }
        for (int v = 1; v < order; ++v) {
            for (int u = 0; u < v; ++u) {
                bool same = (((best_side >> u) ^ (best_side >> v)) & 1u) == 0;
                bool pair = same && (graph[u] & (1u << v));
                int bound = host_loss - mono[u] - mono[v] + pair;
                if (bound <= child_maximum) continue;
                Mask vertices = full ^ (1u << u) ^ (1u << v);
                for (int t = 0; t < 12 && bound > child_maximum; ++t) {
                    Mask side = improve(graph, vertices, t ? (rng() & vertices) : best_side);
                    bound = std::min(bound, cost(graph, vertices, side));
                }
                if (bound > child_maximum) {
                    ++child_exact;
                    Mask fixed = 1u << std::countr_zero(vertices);
                    minimize(graph, vertices ^ fixed, fixed, 0u, 0, bound);
                    if (bound > child_maximum) {
                        child_maximum = bound;
                        child_record_vertices = vertices;
                        child_witness = line;
                    }
                }
            }
        }
    }
    if (!std::cin.eof() || parents != 477142) throw std::runtime_error("incomplete census");
    if (exhaustive(read_graph(child_witness), child_record_vertices) != child_maximum)
        throw std::runtime_error("25-vertex record mismatch");
    if (exhaustive(read_graph(witness), full) != maximum) throw std::runtime_error("record mismatch");
    std::cout << "parents=" << parents << " host_maximum=" << maximum
              << " exact_searches=" << exact << " deletions=" << 351ull * parents
              << " child_maximum=" << child_maximum << " child_exact_searches=" << child_exact
              << "\nchild_record=" << child_witness << " vertices=" << child_record_vertices
              << "\nhost_record=" << witness << '\n';
    return maximum == 23 && child_maximum == 20 ? 0 : 1;
}
