# consecutive-sequences

Code for *A fifth starting sequence for weakly consecutive sequences* (Alexander Curtis).
Archived at Zenodo: [10.5281/zenodo.24736988](https://doi.org/10.5281/zenodo.24736988).

`wcs_check.py` (Python 3, standard library only) checks every computational claim of the paper for all lengths k ≤ 1500:

- enumerates all weakly consecutive sequences (WCS) by the division-slice recursion, cross-checked against brute force for small k and against Table 2 of Garrison–Seiler–Knowles (arXiv:2401.09497);
- checks that the WCS of each length are exactly the sequences obtained from SS1–SS5 by the three rules, and the uniqueness clause;
- lists the lengths where SS1–SS4 alone fail (22, 58, 82, 358, 382, 478, 562, 838, 862, 1282, 1318);
- checks Conjectures 5.2, 5.3 and 5.4 of Garrison–Seiler–Knowles;
- writes N(k) to `N_values.csv`.

```
python3 wcs_check.py          # k <= 1500, about 4 minutes on one core
python3 wcs_check.py 200      # smaller bound
```

It exits with status 1 if any result differs from the paper.
