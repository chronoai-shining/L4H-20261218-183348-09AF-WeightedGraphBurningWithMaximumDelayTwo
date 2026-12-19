#define main author_original_main
#include "verify_trees.cpp"
#undef main

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const int n = stoi(argv[1]);
    if (n < 1 || n > 25) return 2;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    long long trees = 0;
    long long failures[5] = {};
    int deadlines[5] = {};
    for (int W = 2; W <= 4; ++W) {
        deadlines[W] = 1;
        while (deadlines[W] * deadlines[W] < n * W) ++deadlines[W];
    }
    while (cin >> L[0]) {
        if (L[0] != 0) return 3;
        for (int i = 1; i < n; ++i)
            if (!(cin >> L[i]) || L[i] < 1 || L[i] > L[i - 1] + 1) return 3;
        ++trees;
        build_tree_and_dists(n);
        for (int W = 2; W <= 4; ++W) {
            if (!can_burn_uniform(n, W, deadlines[W])) {
                ++failures[W];
                if (failures[W] == 1)
                    cout << "first counterexample at W=" << W << ": " << tree_canon(n) << '\n';
            }
        }
    }
    if (!cin.eof() || trees == 0) return 4;
    for (int W = 2; W <= 4; ++W)
        cout << "n=" << n << " W=" << W << " deadline=" << deadlines[W]
             << " trees=" << trees << " counterexamples=" << failures[W] << '\n';
}
