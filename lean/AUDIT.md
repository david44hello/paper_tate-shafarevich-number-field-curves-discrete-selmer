# Kernel axiom audit

Lean reported dependencies for 23 distinct declarations in 23 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DiscreteSelmer.Paper.corollary_3_4_ab_tate_injective` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.corollary_3_4_ab_tate_kernel` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.discrete_selmer_conjecture` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.example_2_everywhere_good_reduction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.example_2_q_t_branch_square_classes` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.example_2_q_t_seven_dim_torus` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.hensel_principal_unit_root` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.lemma_2_1_norm_number` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.lemma_2_2_norm_local` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.lemma_2_3_norm_vertical` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.lemma_3_2_ab_geom` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.lemma_3_3_ab_extend` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.lemma_4_1_hi_constants` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.prop_2_4_kummer_quotient_surjective` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.prop_2_4_linear_factors_indep` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.prop_2_4_norm_curve` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.prop_4_2_hi_special` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.prop_4_2_incidence_dimension_and_pairing` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.prop_4_3_hi_choices` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.theorem_1_1_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.theorem_1_2_mainab` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.theorem_3_1_ab_point` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `DiscreteSelmer.Paper.theorem_4_4_hi_solvable` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
