// Enumerate the bounded-adhesion quotient graphs before expanding their children.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Edge = std::pair<int, int>;
constexpr int low[] = {1, 2, 4, 6};
constexpr int high[] = {1, 3, 7, 15};

bool hits_power(int lo, int hi) {
    int target = 4;
    while (target < lo) target *= 2;
    return target <= hi;
}

struct Branch {
    int order;
    std::vector<int> colors;
    std::vector<Edge> edges;
    std::vector<int> ports;
};

class Search {
    static constexpr int max_items = 11;
    int order, width, boundary;
    bool plain;
    int palette;
    const std::vector<Branch>& branches;
    int homes, singles, four_poles, five_poles, items, exterior;
    std::array<int, max_items> degree{}, kind{};
    std::array<std::array<int, max_items>, max_items> matrix{};
    std::vector<Edge> quotient_edges;
    std::array<std::vector<int>, max_items> slots;
    std::array<int, 2 * max_items * 3> landing{};
    std::vector<Edge> internal_edges;
    bool order_possible[5][5][64]{};
    std::unordered_set<std::string> explored;


    bool viable_quotient() const {
        for (int mask = 1; mask < (1 << exterior); ++mask) {
            if (!(mask & (mask - 1)) && kind[__builtin_ctz(unsigned(mask))] < 2)
                continue;
            int cut = 0;
            for (int u = 0; u < exterior; ++u)
                if (mask & (1 << u))
                    for (int v = 0; v < items; ++v)
                        if (!(mask & (1 << v))) cut += matrix[u][v];
            if (cut < 4) return false;
        }
        // Canonicalize the quotient only under permutations of equal-role items.
        std::array<int, max_items> perm{};
        for (int i = 0; i < items; ++i) perm[i] = i;
        auto canonical = [&](auto&& self, int start) -> bool {
            if (start == exterior) {
                for (int u = 0; u < exterior; ++u)
                    for (int v = u + 1; v < items; ++v) {
                        int comparison = matrix[u][v] - matrix[perm[u]][perm[v]];
                        if (comparison) return comparison < 0;
                    }
                return true;
            }
            int end = start + 1;
            while (end < exterior && kind[end] == kind[start]) ++end;
            do {
                if (!self(self, end)) return false;
            } while (std::next_permutation(perm.begin() + start, perm.begin() + end));
            return true;
        };
        return canonical(canonical, 0);
    }

    void quotient(int from, int to, int budget) {
        if (from == exterior) {
            if (degree[exterior] == 0 && viable_quotient()) expand_quotient();
            return;
        }
        if (degree[from] == 0) {
            for (int v = from + 1; v + 1 < exterior; ++v) {
                if (kind[v] != kind[v + 1] || matrix[from][v] <= matrix[from][v + 1])
                    continue;
                // This swap would improve the quotient if previous rows tie.
                int previous = 0;
                while (previous < from && matrix[previous][v] == matrix[previous][v + 1])
                    ++previous;
                if (previous == from) return;
            }
            quotient(from + 1, from + 2, budget);
            return;
        }
        int remaining = 0;
        for (int v = to; v < items; ++v) remaining += degree[v];
        if (remaining < degree[from]) return;
        for (int v = to; v < items; ++v) {
            if (!degree[v]) continue;
            // On each adhesion a home vertex can account for at most one crossing.
            int cost = from >= homes
                || (width >= 5 && v >= homes && matrix[from][v] > 0);
            if (cost > budget) continue;
            if (kind[from] < 2) {
                if (v == exterior && matrix[from][v] >= boundary - 3) continue;
                if (kind[v] < 2 && matrix[from][v]) continue;
            }
            --degree[from];
            --degree[v];
            ++matrix[from][v];
            ++matrix[v][from];
            quotient(from, v, budget - cost);
            --matrix[from][v];
            --matrix[v][from];
            ++degree[from];
            ++degree[v];
        }
    }

    void expand_quotient() {
        quotient_edges.clear();
        for (auto& item_slots : slots) item_slots.clear();
        for (int u = 0; u < exterior; ++u) {
            for (int v = u + 1; v < items; ++v) {
                for (int j = 0; j < matrix[u][v]; ++j) {
                    int edge = int(quotient_edges.size());
                    quotient_edges.emplace_back(u, v);
                    slots[u].push_back(2 * edge);
                    slots[v].push_back(2 * edge + 1);
                }
            }
        }
        for (int u = 0; u < homes + singles; ++u)
            for (int slot : slots[u]) landing[slot] = u;
        for (int slot : slots[exterior]) landing[slot] = order;
        internal_edges.clear();
        std::vector<int> colors(homes + singles, -1);
        expand_block(homes + singles, colors);
    }

    void expand_block(int item, std::vector<int>& colors) {
        int used = int(colors.size());
        if (item == exterior) {
            if (used == order) check_graph(colors);
            return;
        }
        for (const auto& branch : branches) {
            if (int(branch.ports.size()) != kind[item] + 2 || used + branch.order > order)
                continue;
            if ((item + 1 == exterior) != (used + branch.order == order)) continue;
            int saved_edges = int(internal_edges.size());
            for (auto [u, v] : branch.edges) internal_edges.emplace_back(used + u, used + v);
            colors.insert(colors.end(), branch.colors.begin(), branch.colors.end());
            auto ports = branch.ports;
            do {
                // For parallel quotient edges, sort the landings at the earlier end.
                bool canonical = true;
                for (int j = 1; j < int(ports.size()); ++j) {
                    int a = slots[item][j - 1], b = slots[item][j];
                    if (a % 2 == 0 && b % 2 == 0
                        && quotient_edges[a / 2].second == quotient_edges[b / 2].second
                        && ports[j - 1] > ports[j]) {
                        canonical = false;
                        break;
                    }
                }
                if (!canonical) continue;
                for (int j = 0; j < int(ports.size()); ++j)
                    landing[slots[item][j]] = used + ports[j];
                expand_block(item + 1, colors);
            } while (std::next_permutation(ports.begin(), ports.end()));
            colors.resize(used);
            internal_edges.resize(saved_edges);
        }
    }

    bool can_avoid(int lo, int hi, int remaining) const {
        if (remaining == 0) return !hits_power(lo, hi);
        for (int color = 0; color < 4; ++color)
            if ((palette & (1 << color))
                && can_avoid(lo + low[color], hi + high[color], remaining - 1))
                return true;
        return false;
    }

    void check_graph(std::vector<int>& colors) {
        std::array<Mask, 64> adj{};
        std::array<int, 64> ports{};
        for (const auto& [u, v] : internal_edges) {
            adj[u] |= Mask(1) << v;
            adj[v] |= Mask(1) << u;
        }
        for (int i = 0; i < int(quotient_edges.size()); ++i) {
            int u = landing[2 * i], v = landing[2 * i + 1];
            if (v == order) {
                // Five-poles with a leaf are generated once by the driver.
                if (++ports[u] > 1) return;
                continue;
            }
            if (adj[u] & (Mask(1) << v)) return;
            if (adj[u] & adj[v]) return;  // Triangle in the skeleton.
            adj[u] |= Mask(1) << v;
            adj[v] |= Mask(1) << u;
        }

        if (!plain) {
            // Cache repeated labeled expansions. Clearing the cache only costs time.
            if (explored.size() >= 100000) explored.clear();
            std::string key(reinterpret_cast<const char*>(adj.data()), order * sizeof(Mask));
            for (int color : colors) key.push_back(char(color + 1));
            if (!explored.insert(std::move(key)).second) return;
        }

        std::unordered_set<Mask> cycle_sets;
        for (int start = 0; start < order; ++start) {
            Mask allowed = ~((Mask(1) << start) - 1);
            auto visit = [&](auto&& self, int v, Mask path, int count) -> bool {
                if (count >= 3 && (adj[v] & (Mask(1) << start))) {
                    if (plain) {
                        if (hits_power(count, count)) return false;
                    } else if (cycle_sets.insert(path).second) {
                        int lo = 0, hi = 0, unknown = 0;
                        for (Mask vertices = path; vertices; vertices &= vertices - 1) {
                            int color = colors[__builtin_ctzll(vertices)];
                            if (color < 0) ++unknown;
                            else { lo += low[color]; hi += high[color]; }
                        }
                        if (!can_avoid(lo, hi, unknown)) return false;
                    }
                }
                Mask candidates = adj[v] & allowed & ~path;
                while (candidates) {
                    int w = __builtin_ctzll(candidates);
                    candidates &= candidates - 1;
                    if (!self(self, w, path | (Mask(1) << w), count + 1)) return false;
                }
                return true;
            };
            if (!visit(visit, start, Mask(1) << start, 1)) return;
        }

        struct Constraint { unsigned unknown; int lo, hi; };
        std::vector<Constraint> constraints;
        for (Mask cycle : cycle_sets) {
            Constraint c{0, 0, 0};
            for (Mask vertices = cycle; vertices; vertices &= vertices - 1) {
                int v = __builtin_ctzll(vertices);
                if (colors[v] == -1) c.unknown |= 1u << v;
                else { c.lo += low[colors[v]]; c.hi += high[colors[v]]; }
            }
            if (!can_avoid(c.lo, c.hi, __builtin_popcount(c.unknown))) return;
            if (c.unknown) constraints.push_back(c);
        }
        auto assign = [&](auto&& self, int v) -> void {
            if (v == homes + singles) {
                for (int color : colors) std::cout << color << ' ';
                for (int u = 0; u < order; ++u) {
                    Mask neighbors = adj[u] & ~((Mask(1) << (u + 1)) - 1);
                    while (neighbors) {
                        int w = __builtin_ctzll(neighbors);
                        neighbors &= neighbors - 1;
                        std::cout << u << ' ' << w << ' ';
                    }
                }
                std::cout << '\n';
                return;
            }
            unsigned bit = 1u << v;
            for (int color = 0; color < 4; ++color) {
                if (!(palette & (1 << color))) continue;
                bool possible = true;
                for (auto& c : constraints) if (c.unknown & bit) {
                    c.lo += low[color];
                    c.hi += high[color];
                    int unassigned = __builtin_popcount(c.unknown >> (v + 1));
                    if (!can_avoid(c.lo, c.hi, unassigned)) possible = false;
                }
                if (possible) { colors[v] = color; self(self, v + 1); }
                for (auto& c : constraints) if (c.unknown & bit) {
                    c.lo -= low[color];
                    c.hi -= high[color];
                }
            }
            colors[v] = -1;
        };
        assign(assign, 0);
    }

public:
    Search(int n, int t, int colors, const std::vector<Branch>& candidates)
        : order(n), width(t), boundary(4 + n % 2), plain(colors == 1),
          palette(colors), branches(candidates) {
        order_possible[0][0][0] = true;
        for (int fours = 0; fours <= 4; ++fours) {
            for (int fives = 0; fives <= 4; ++fives) {
                if (!fours && !fives) continue;
                for (const auto& branch : branches) {
                    int even = branch.order % 2 == 0;
                    int odd = 1 - even;
                    if (fours < even || fives < odd) continue;
                    for (int size = branch.order; size <= order; ++size)
                        order_possible[fours][fives][size] |=
                            order_possible[fours - even][fives - odd][size - branch.order];
                }
            }
        }
    }

    void run() {
        for (homes = 0; homes <= width + 1; ++homes) {
            int incidence_budget = 2 * (width + 1) + homes - boundary;
            for (singles = 0; 3 * singles <= incidence_budget; ++singles) {
                for (four_poles = 0; 3 * singles + 4 * four_poles <= incidence_budget;
                     ++four_poles) {
                    for (five_poles = 0; 3 * singles + 4 * four_poles + 5 * five_poles <= incidence_budget;
                         ++five_poles) {
                        if (width == 4 && five_poles) break;
                        int remaining = order - homes - singles;
                        if (remaining < 0 || !order_possible[four_poles][five_poles][remaining])
                            continue;

                        exterior = homes + singles + four_poles + five_poles;
                        items = exterior + 1;
                        for (int i = 0; i < items; ++i) {
                            if (i < homes + singles) {
                                kind[i] = (i < homes) ? 0 : 1;
                                degree[i] = 3;
                            } else if (i < exterior) {
                                kind[i] = (i < exterior - five_poles) ? 2 : 3;
                                degree[i] = kind[i] + 2;
                            } else {
                                kind[i] = 4;
                                degree[i] = boundary;
                            }
                        }
                        quotient(0, 1, width + 1 - homes);
                    }
                }
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || argc > 4) return 2;
    int order = std::stoi(argv[1]);
    int width = (argc >= 3) ? std::stoi(argv[2]) : 4;
    int palette = 15;
    if (argc == 4) palette = std::string(argv[3]) == "plain" ? 1 : std::stoi(argv[3]);
    if (palette < 1 || palette > 15) return 2;
    if (width < 4 || width > 5 || order < 3 || order > 63 || (width == 4 && order % 2))
        return 2;
    std::vector<Branch> branches;
    for (int n, edge_count; std::cin >> n >> edge_count;) {
        Branch branch{n, std::vector<int>(n), {}, {}};
        std::vector<int> deficit(n, 3);
        for (int& color : branch.colors) {
            std::cin >> color;
            if (color < 0 || color > 3 || !(palette & (1 << color))) return 2;
        }
        for (int u, v, i = 0; i < edge_count; ++i) {
            std::cin >> u >> v;
            branch.edges.emplace_back(u, v);
            --deficit[u];
            --deficit[v];
        }
        for (int v = 0; v < n; ++v)
            for (int j = 0; j < deficit[v]; ++j) branch.ports.push_back(v);
        if (n < 2 || int(branch.ports.size()) != 4 + n % 2) return 2;
        branches.push_back(std::move(branch));
    }
    Search(order, width, palette, branches).run();
}
