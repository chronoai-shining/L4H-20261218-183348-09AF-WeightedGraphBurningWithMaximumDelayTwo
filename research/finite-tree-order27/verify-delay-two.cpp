#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

using Mask = std::uint32_t;
constexpr int maxOrder = 27;
constexpr int maxRadius = 3;

struct TreeCover {
    int order;
    Mask all;
    std::array<std::array<Mask, maxOrder>, maxRadius + 1> ball{};
    std::array<int, maxRadius + 1> count{};
    std::array<int, maxOrder> slots{};
    int positiveSlots = 0;
    int spareSlots;
    int deadline;

    explicit TreeCover(int n) : order(n), all((Mask{1} << n) - 1), deadline(1) {
        while (deadline * deadline < 2 * order) ++deadline;
        spareSlots = std::min(2, deadline);
        for (int round = 1; round <= deadline - spareSlots; ++round)
            slots[positiveSlots++] = (deadline - round) / 2;
    }

    void prepare(const std::array<int, maxOrder>& level) {
        std::array<Mask, maxOrder> adjacent{};
        std::array<int, maxOrder> path{};
        for (int vertex = 1; vertex < order; ++vertex) {
            int parent = path[level[vertex] - 1];
            adjacent[parent] |= Mask{1} << vertex;
            adjacent[vertex] |= Mask{1} << parent;
            path[level[vertex]] = vertex;
        }
        for (int vertex = 0; vertex < order; ++vertex) {
            Mask reached = Mask{1} << vertex;
            Mask frontier = reached;
            for (int radius = 1; radius <= slots[0]; ++radius) {
                Mask next = 0;
                while (frontier != 0) {
                    int current = __builtin_ctz(frontier);
                    frontier &= frontier - 1;
                    next |= adjacent[current];
                }
                frontier = next & ~reached;
                reached |= frontier;
                ball[radius][vertex] = reached;
            }
        }
    }

    bool exactSearch(int slot, Mask covered) const {
        int missing = __builtin_popcount(all & ~covered);
        if (missing <= spareSlots) return true;
        if (slot == positiveSlots) return false;
        int radius = slots[slot];
        int maximum = __builtin_popcount(ball[radius][0]);
        if (missing > spareSlots + maximum * (positiveSlots - slot)) return false;
        for (int index = 0; index < count[radius]; ++index) {
            Mask next = covered | ball[radius][index];
            if (next != covered && exactSearch(slot + 1, next)) return true;
        }
        return false;
    }

    bool canCover() {
        Mask covered = 0;
        for (int slot = 0; slot < positiveSlots; ++slot) {
            int radius = slots[slot];
            Mask best = 0;
            for (int v = 0; v < order; ++v) {
                Mask gain = ball[radius][v] & ~covered;
                if (__builtin_popcount(gain) > __builtin_popcount(best)) best = gain;
            }
            covered |= best;
            if (__builtin_popcount(all & ~covered) <= spareSlots) return true;
        }
        if (positiveSlots == 0) return order <= spareSlots;

        for (int radius = 1; radius <= slots[0]; ++radius) {
            auto& row = ball[radius];
            std::sort(row.begin(), row.begin() + order, [](Mask a, Mask b) {
                int ca = __builtin_popcount(a), cb = __builtin_popcount(b);
                return ca != cb ? ca > cb : a > b;
            });
            int kept = 0;
            for (int index = 0; index < order; ++index) {
                Mask candidate = row[index];
                bool contained = false;
                for (int prior = 0; prior < kept; ++prior) {
                    if ((candidate & row[prior]) == candidate) {
                        contained = true;
                        break;
                    }
                }
                if (!contained) row[kept++] = candidate;
            }
            count[radius] = kept;
        }
        return exactSearch(0, 0);
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int order = std::stoi(argv[1]);
    if (order < 1 || order > maxOrder) return 2;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    TreeCover cover(order);
    std::array<int, maxOrder> level{};
    std::uint64_t total = 0;
    std::uint64_t failures = 0;
    while (std::cin >> level[0]) {
        if (level[0] != 0) return 3;
        for (int i = 1; i < order; ++i)
            if (!(std::cin >> level[i]) || level[i] < 1 || level[i] > level[i - 1] + 1)
                return 3;
        cover.prepare(level);
        ++total;
        if (!cover.canCover()) {
            ++failures;
            if (failures == 1) {
                std::cout << "first uncovered tree:";
                for (int i = 0; i < order; ++i) std::cout << ' ' << level[i];
                std::cout << '\n';
            }
        }
        if (total % 20'000'000 == 0)
            std::cerr << "order=" << order << " processed=" << total << '\n';
    }
    if (!std::cin.eof() || total == 0) return 4;
    std::cout << "order=" << order << " delay=2 deadline=" << cover.deadline
              << " processed=" << total << " counterexamples=" << failures << '\n';
}
