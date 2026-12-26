# Online bucketed cuckoo insertion below the placement threshold

Zenodo: [doi:10.5281/zenodo.24713783](https://doi.org/10.5281/zenodo.24713783) (all versions).

**Author:** Yitzchak Shmalo (Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem)

## Overview

For bucketed cuckoo hashing with $n$ buckets of fixed capacity $b \ge 2$ and limiting placement threshold $c_b$, this paper proves that for every fixed additive gap $\varepsilon \in (0, c_b)$, a stopped slot-labelled local-search algorithm using one auxiliary integer per slot inserts all $m = \lfloor (c_b - \varepsilon) b n \rfloor$ keys with probability $1 - o(1)$ in deterministic worst-case amortized time $O(b/\varepsilon)$ per insertion (including unsuccessful runs).
For capacity $b = 1$, breadth-first augmenting insertion succeeds with probability $1 - o(1)$ in expected time $O(\varepsilon^{-1})$ per insertion up to load $1/2 - \varepsilon$.

## Repository contents

- `main.tex`, [`main.pdf`](main.pdf) — manuscript source and compiled PDF.
- `figures/` — vector PDF figures (`fig1_sprinkling_density_slack.pdf`, `fig2_amortized_work_vs_gap.pdf`, `fig3_label_potential_and_audit.pdf`).
- `scripts/` — exact-arithmetic verification scripts (`explore.py`, `audit.py`, `independent_audit.py`) and saved execution outputs.
- `SHA256SUMS`, `LICENSE` — integrity hashes and licenses (CC BY 4.0 for text/figures; MIT for scripts).
