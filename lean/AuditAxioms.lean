import PoincareWalls

/-!
# Axiom Audit for `PoincareWalls` (ARR-2026-3Q0VH7PMNV8C9VQE v2)

Prints `#print axioms` for all 32 main theorems across all 7 sections.
CI enforces zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
-/

-- Section 1: Ordered-Field Core, Cauchy-Schwarz, Box Sums, & Rational Bernoulli Tilt
#print axioms PoincareWalls.bernoulli_sub_le_pow
#print axioms PoincareWalls.rational_tilt_base_spec
#print axioms PoincareWalls.sumFin_cauchy_schwarz
#print axioms PoincareWalls.sumBox_cauchy_schwarz
#print axioms PoincareWalls.sumBox_shift_fwd
#print axioms PoincareWalls.sumBox_block_decomp

-- Section 2: Concrete Matricial SU(n) / su(n) Adjoint Model
#print axioms PoincareWalls.su_basis_count
#print axioms PoincareWalls.su_dim_pos_iff
#print axioms PoincareWalls.trInner_symm
#print axioms PoincareWalls.trInner_self_nonneg
#print axioms PoincareWalls.trInner_self_eq_zero_iff
#print axioms PoincareWalls.su_gellmann_generators_valid
#print axioms PoincareWalls.su_adjoint_preserves_lie_and_laws
#print axioms PoincareWalls.su_adjoint_preserves_trInner
#print axioms PoincareWalls.su_nonvacuity_witness

-- Section 3: Discrete Bochner-Weitzenbock & Block-Map Reconciliation (Q_avg vs Q_line)
#print axioms PoincareWalls.discrete_bochner_weitzenbock
#print axioms PoincareWalls.hodgeEnergy_constant_zero
#print axioms PoincareWalls.qAvg_and_qLine_constant_action
#print axioms PoincareWalls.qAvg_contraction_sharp
#print axioms PoincareWalls.qAvg_contraction_d_ge_3
#print axioms PoincareWalls.qLine_upper_bound
#print axioms PoincareWalls.qLine_counterexample_to_contraction

-- Section 4: Wall 1 (Constant Sector) & Wall 2 (v1 Half-Period Square Wave)
#print axioms PoincareWalls.wall1_constant_sector_lower_bound
#print axioms PoincareWalls.wall1_constant_sector_lower_bound_qLine
#print axioms PoincareWalls.wall1_unweighted_gate_false
#print axioms PoincareWalls.constant_not_fluctuation
#print axioms PoincareWalls.wall2_fluctuation_squareMode_bound
#print axioms PoincareWalls.wall2_unweighted_quotient_gate_false

-- Section 5: Wall 3 (Weight-Invariant Sharp Quadratic Kernel Walls in ker Q_avg \cap ker Q_line)
#print axioms PoincareWalls.triCell_exact_identities
#print axioms PoincareWalls.wall3_triWave_weight_invariant_lower_bound
#print axioms PoincareWalls.wall3_weight_invariant_gate_false
#print axioms PoincareWalls.wall3_rampWave_weight_invariant_lower_bound

-- Section 6: Constructive Block-Neumann Upper Bound, Dichotomy, & Combes-Thomas Decay
#print axioms PoincareWalls.poincare_1d_path_exact
#print axioms PoincareWalls.poincare_d_cube_tensor
#print axioms PoincareWalls.constructive_block_poincare_upper_bound
#print axioms PoincareWalls.weighted_block_poincare_Nprime_uniform
#print axioms PoincareWalls.exact_poincare_closure_L2_L3
#print axioms PoincareWalls.abstract_combes_thomas_kernel_decay
#print axioms PoincareWalls.physical_shell_combes_thomas_Nprime_uniform

-- Section 7: Concrete Quantitative Certificates (Zero Floats, Zero native_decide)
#print axioms PoincareWalls.concrete_quantitative_certificates
