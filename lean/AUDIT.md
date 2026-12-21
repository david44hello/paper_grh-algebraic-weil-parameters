# Kernel axiom audit

Lean reported dependencies for 36 distinct declarations in 36 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GrhAlgebraicWeil.abel_laplace_real_part_bound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.band_subdivision_exp_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.centralizer_dim_le_two_g` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.cm_h1_splits_into_2g_lines` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.cm_trace_form_self_adjoint_and_galois_average` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.cm_type_difference_span` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.corollary_4_1_products_cm_and_diagonal` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.corollary_4_2_fermat_septic_orbit` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.diagonal_hypersurface_euler_char` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.diagonal_hypersurface_primitive_trace_count` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.exclude_critical_line_pole` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.fermat_septic_beyond_imaginary_quadratic` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.fermat_septic_jump_values` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.galois_orbit_averaging_semisimple` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.genuine_rep_trace_and_invariants` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.haar_pushforward_lintegral` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.irreducible_constituent_entire_grh` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.jensen_poisson_quotient_order_one` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.laplace_kernel_and_linear_integrals` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.local_euler_and_gamma_units` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.monomial_proj_hom_and_cycle_product` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.order_at_most_one_of_r_log_r` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.partial_summation_poly_bound` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.poisson_kernel_bound_three` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.potentially_abelian_closure` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.proposition_2_1_from_cm_marking` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.proposition_2_1_model` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.return_elem_mem_HK_and_conjugacy` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.support_generated_image_eq_range` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.theorem_1_1_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.theorem_1_1_original_zeros` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.theorem_2_2_bands` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.theorem_2_2_von_liechtenstein_Cstar` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.theorem_4_1_geometric` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.unshifted_critical_line_shift` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrhAlgebraicWeil.weil_theory_nonvacuous` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
