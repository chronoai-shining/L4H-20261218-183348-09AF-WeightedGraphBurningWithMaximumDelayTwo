# Uniform-delay burning at order 25

The search checked 104,636,890 unlabeled trees on 25 vertices at each of delays 2, 3, and 4. The respective deadlines were 8, 9, and 10. Every tree passed the distance-ball covering check. The tree count matches OEIS A000055. [Source question and covering reduction](https://arxiv.org/pdf/2612.24508v1) · [Tree count](https://oeis.org/A000055)

Nauty 2.9.3 generated the trees as level sequences. The coverage test uses Tianxing Yu’s ancillary C++ program, including its greedy success check and exact search when needed. The full run used the same coverage routines and reader as the driver below. A replay of the published driver at orders 6 and 12 checked 6 and 551 trees respectively. [Tianxing Yu’s ancillary code](https://arxiv.org/src/2612.24508v1/anc/verify_trees.cpp) · [Nauty releases](https://pallini.di.uniroma1.it/)

Save Yu’s ancillary file as verify_trees.cpp beside the driver. Its SHA-256 is 5c1d997735a6fc89c24845fe22b6978ba10e016645acb0790b616f23ec67e441. Build Nauty’s gentreeg from version 2.9.3 and put it on PATH. Run with a shell that supports pipefail.

    set -o pipefail
    c++ -O3 -std=c++17 order25-driver.cpp -o verify-burning
    gentreeg -l -q 25 | ./verify-burning 25

The completed search took 1509.388 seconds and exited zero.

    n=25 W=2 deadline=8 trees=104636890 counterexamples=0
    n=25 W=3 deadline=9 trees=104636890 counterexamples=0
    n=25 W=4 deadline=10 trees=104636890 counterexamples=0

The all-orders questions remain open. Codex prepared and checked the search. Original contributions are licensed under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
