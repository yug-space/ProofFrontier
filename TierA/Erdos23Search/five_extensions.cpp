// Exhaustive search over five arbitrary vertices added to a balanced C5 with
// four vertices in each class. Compile with c++ -O3 -std=c++20 five_extensions.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

#include <vector>

namespace {
using Rows = std::array<int, 5>;
using Cost = std::array<int, 160>;

bool edge(int graph, int i, int j) {
    if (i == j) return false;
    if (i > j) std::swap(i, j);
    return (graph >> (j * (j - 1) / 2 + i)) & 1;
}

bool triangleFree(int graph) {
    for (int k = 2; k < 5; ++k)
        for (int j = 1; j < k; ++j)
            for (int i = 0; i < j; ++i)
                if (edge(graph,i,j) && edge(graph,j,k) && edge(graph,i,k)) return false;
    return true;
}

bool canonical(int graph) {
    Rows perm{0, 1, 2, 3, 4};
    do {
        int code = 0;
        for (int j = 1; j < 5; ++j)
            for (int i = 0; i < j; ++i)
                code |= int(edge(graph, perm[i], perm[j])) << (j * (j - 1) / 2 + i);
        if (code < graph) return false;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return true;
}

std::vector<int> maximalIndependent(int graph, int allowed) {
    std::vector<int> indep, maximal;
    for (int mask = 0; mask < 32; ++mask) {
        if ((mask & allowed) != mask) continue;
        bool good = true;
        for (int j = 1; j < 5; ++j)
            for (int i = 0; i < j; ++i)
                if (edge(graph,i,j) && (mask & (1 << i)) && (mask & (1 << j))) good = false;
        if (good) indep.push_back(mask);
    }
    for (int mask : indep) {
        bool canGrow = std::any_of(indep.begin(), indep.end(), [mask](int other) {
            return mask != other && (mask & other) == mask;
        });
        if (!canGrow) maximal.push_back(mask);
    }
    return maximal;
}

// A group of four old vertices chooses an unordered multiset of four
// maximal independent neighbourhoods among the allowed new vertices.
void multiset(const std::vector<int>& sets, std::size_t start, int left,
              Rows& counts, std::vector<Rows>& profiles) {
    if (!left) { profiles.push_back(counts); return; }
    for (std::size_t i = start; i < sets.size(); ++i) {
        for (int v = 0; v < 5; ++v) counts[v] += (sets[i] >> v) & 1;
        multiset(sets, i, left - 1, counts, profiles);
        for (int v = 0; v < 5; ++v) counts[v] -= (sets[i] >> v) & 1;
    }
}

bool groupColour(int group, int rotation) {
    int i = (group - rotation + 5) % 5;
    return i == 0 || i == 2;
}

struct Search {
    std::uint64_t profiles = 0, trees = 0, rejected = 0, survivors = 0;
    std::array<std::vector<Cost>,5> costs;
    std::array<Cost,6> remaining{};
    std::array<std::uint64_t,6> subtree{};

    void inspect(int depth, const Cost& cost) {
        ++trees;
        for (std::size_t c = 0; c < cost.size(); ++c) {
            if (cost[c] + remaining[depth][c] <= 25) {
                rejected += subtree[depth];
                return;
            }
        }
        if (depth == 5) { ++survivors; return; }
        for (const auto& extra : costs[depth]) {
            Cost next;
            for (std::size_t c = 0; c < cost.size(); ++c) next[c] = cost[c] + extra[c];
            inspect(depth + 1, next);
        }
    }

    void test(int graph, const Rows& type, const Rows& sizes) {
        Cost base{};
        // Each of the five cuts loses precisely one pair of consecutive core classes.
        for (int r = 0; r < 5; ++r) for (int fresh = 0; fresh < 32; ++fresh) {
            int value = 0;
            for (int i = 0; i < 5; ++i)
                if (groupColour(i,r) == groupColour((i+1)%5,r))
                    value += sizes[i] * sizes[(i+1)%5];
            for (int j = 1; j < 5; ++j) for (int i = 0; i < j; ++i)
                if (edge(graph,i,j) && !(((fresh >> i) ^ (fresh >> j)) & 1)) ++value;
            base[32*r + fresh] = value;
        }
        for (int group = 0; group < 5; ++group) {
            int allowed = 0;
            for (int v = 0; v < 5; ++v)
                if (type[v] == group || (type[v] + 2) % 5 == group) allowed |= 1 << v;
            auto sets = maximalIndependent(graph, allowed);
            Rows counts{};
            std::vector<Rows> assignments;
            multiset(sets, 0, sizes[group], counts, assignments);
            costs[group].clear();
            for (auto a : assignments) {
                Cost extra{};
                for (int r = 0; r < 5; ++r) for (int fresh = 0; fresh < 32; ++fresh)
                    for (int v = 0; v < 5; ++v)
                        if (groupColour(group,r) == bool((fresh >> v) & 1))
                            extra[32*r + fresh] += a[v];
                costs[group].push_back(extra);
            }
        }
        subtree[5] = 1;
        for (int d = 4; d >= 0; --d) {
            for (std::size_t c = 0; c < base.size(); ++c) {
                int maximum = 0;
                for (const auto& extra : costs[d]) maximum = std::max(maximum, extra[c]);
                remaining[d][c] = remaining[d+1][c] + maximum;
            }
            subtree[d] = subtree[d+1] * costs[d].size();
        }
        profiles += subtree[0];
        inspect(0, base);
    }
};
} // namespace

// Cost of an entire attachment box is bounded by a single cut. For each
// core class, each copy can meet an independent subset of the allowed outer
// vertices. Maximize the incident loss per copy for this cut.
struct BoxCut {
    int first, second, fixed;
    Rows coefficients;
    int bound(const Rows& sizes) const {
        int value = fixed + sizes[first] * sizes[second];
        for (int g = 0; g < 5; ++g) value += sizes[g] * coefficients[g];
        return value;
    }
};

std::vector<BoxCut> boxCuts(int graph, const Rows& type) {
    std::array<std::vector<int>,5> permitted;
    for (int g = 0; g < 5; ++g) {
        int allowed = 0;
        for (int v = 0; v < 5; ++v)
            if (type[v] == g || (type[v]+2)%5 == g) allowed |= 1<<v;
        permitted[g] = maximalIndependent(graph, allowed);
    }
    std::vector<BoxCut> out;
    for (int r = 0; r < 5; ++r) {
        int first = 0;
        while (groupColour(first,r) != groupColour((first+1)%5,r)) ++first;
        for (int fresh = 0; fresh < 32; ++fresh) {
            BoxCut cut{first, (first+1)%5, 0, {}};
            for (int j = 1; j < 5; ++j) for (int i = 0; i < j; ++i)
                if (edge(graph,i,j) && !(((fresh >> i) ^ (fresh >> j)) & 1)) ++cut.fixed;
            for (int g = 0; g < 5; ++g) {
                int same = groupColour(g,r) ? fresh : 31^fresh;
                for (int mask : permitted[g])
                    cut.coefficients[g] = std::max(cut.coefficients[g], std::popcount(unsigned(same & mask)));
            }
            out.push_back(cut);
        }
    }
    std::stable_sort(out.begin(),out.end(),[](const BoxCut& a, const BoxCut& b) {
        constexpr Rows balanced{4,4,4,4,4};
        return a.bound(balanced) < b.bound(balanced);
    });
    return out;
}

int main(int argc, char** argv) {
    bool allSizes = argc == 2 && std::string(argv[1]) == "--all-sizes";
    if (argc != 1 && !allSizes) return 2;
    std::vector<Rows> sizes;
    if (allSizes) {
        for (int a=0; a<=20; ++a)
            for (int b=0; a+b<=20; ++b)
                for (int c=0; a+b+c<=20; ++c)
                    for (int d=0; a+b+c+d<=20; ++d)
                        sizes.push_back({a,b,c,d,20-a-b-c-d});
    } else {
        sizes.push_back({4,4,4,4,4});
    }
    std::uint64_t bounded=0, refined=0;
    Search search;
    int outer = 0;
    for (int graph = 0; graph < 1024; ++graph) {
        if (!triangleFree(graph) || !canonical(graph)) continue;
        ++outer;
        // A new vertex can meet at most two nonconsecutive old classes.
        // Rotate its first allowed pair to {0,2}, also valid for empty supports.
        for (int code = 0; code < 625; ++code) {
            Rows type{};
            int digits = code;
            for (int v = 1; v < 5; ++v) { type[v] = digits % 5; digits /= 5; }
            if (allSizes) {
                auto cuts = boxCuts(graph,type);
                for (const auto& counts : sizes) {
                    if (std::any_of(cuts.begin(), cuts.end(),
                        [&](const BoxCut& cut) { return cut.bound(counts) <= 25; })) {
                        ++bounded;
                    } else {
                        ++refined;
                        search.test(graph,type,counts);
                    }
                }
            } else {
                search.test(graph, type, sizes.front());
            }
        }
    }
    if (allSizes) std::cout << "size_vectors=" << sizes.size() << " certified_boxes=" << bounded
                            << " refined_boxes=" << refined << '\n';
    std::cout << "outer_types=" << outer << " type_assignments=" << outer * 625
              << " profiles=" << search.profiles << " search_nodes=" << search.trees
              << " rejected=" << search.rejected << " surviving_profiles=" << search.survivors << '\n';
    if (allSizes && (sizes.size() != 10626 || bounded + refined != sizes.size()*8750)) return 2;
    if (outer != 14 || search.profiles != search.rejected + search.survivors) return 2;
    return search.survivors ? 1 : 0;
}
