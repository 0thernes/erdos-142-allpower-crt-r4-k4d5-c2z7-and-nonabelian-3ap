-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave9Sovereign
import Solution

/-!
# Axiom Footprint Audit (`VerifyAxioms.lean`)

Prints the exact kernel axiom dependencies of every headline theorem, non-vacuity control,
and Palomar challenge solution in `Wave9Sovereign`.
Expected output: strictly within `[propext, Classical.choice, Quot.sound]` (zero custom axioms,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/

-- Core
#print axioms Wave9Sovereign.dvd_of_pow_dvd_pow
#print axioms Wave9Sovereign.exp_beats_const_nat

-- Pillar 1: All-Power Ranked CRT
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.reverse_rank_powdiff_free
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.crt_glue_ranked_pow
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.ranked_pow_word_power
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.amplify_to_every_N_pow
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.prime_power_chain_free_digit_lift_pow
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.semiprime_set_free_digit_lift_pow
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.fermat_prime_oriented_chain
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.tiny_vector_crt_amplification
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.fourth_power_crt_allN_109_120
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.fourth_power_109_120_beats_best_prime_ruzsa_p17
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.sixth_power_crt_allN_18_19
#print axioms Wave9Sovereign.AllPowerSarkozyCRT.cubic_composite_91_allN_137_159

-- Pillar 2: Universal Karp Dual & k=4 D=5
#print axioms Wave9Sovereign.DFlowK4D5.karp_dual_implies_rk_allN
#print axioms Wave9Sovereign.DFlowK4D5.r4_allN_le_4_div_7_plus_16
#print axioms Wave9Sovereign.DFlowK4D5.beta4_D5_D6_exact_4_div_7
#print axioms Wave9Sovereign.DFlowK4D5.r3_allN_le_4_div_9_plus_16
#print axioms Wave9Sovereign.DFlowK4D5.beta3_plateau_4_to_8_exact
#print axioms Wave9Sovereign.DFlowK4D5.r5_allN_le_4_div_5_plus_4
#print axioms Wave9Sovereign.DFlowK4D5.beta5_plateau_1_to_4_exact

-- Pillar 3: Exact c2(Z/7Z) = 22 & CRT Supermultiplicativity
#print axioms Wave9Sovereign.CornersExactZ7AndCRT.corners_crt_supermultiplicative
#print axioms Wave9Sovereign.CornersExactZ7AndCRT.corners2d_z7_ge_22
#print axioms Wave9Sovereign.CornersExactZ7AndCRT.corners2d_z7_le_22
#print axioms Wave9Sovereign.CornersExactZ7AndCRT.exact_corners2d_z7
#print axioms Wave9Sovereign.CornersExactZ7AndCRT.corners2d_crt_corollaries

-- Pillar 4: Odd-Order Equivalence, Infinite Dihedral 3-Way Chasm & 13-Group Table
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.finGroup_pow_order_eq_e
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.odd_order_sq_injective
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.odd_order_ss_iff_eqne
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_ss_le_one_plus_r3_zm
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_prog_iff_two_slices
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_eqne_ge_m_plus_one
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_even_eqne_ge_m_plus_two
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.nonabelian_13_groups_witnesses
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_prog_exact_D6_to_D18
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_ss_upper_bounds_D6_to_D18
#print axioms Wave9Sovereign.NonAbelianThreeWayChasm.exact_order_6_and_8_three_way

-- Non-Vacuity & Adversarial Controls
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p1_not_pow4_free_01
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p1_fermat_chain_r4_p5
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p2_all_true_not_4ap_free
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p2_beats_17_over_29
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p3_full_grid_not_corner_free
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p4_sq_not_injective_D6_Q8
#print axioms Wave9Sovereign.NonVacuityAndControls.control_p4_strict_three_way_separation_D8

-- Palomar Solution Targets C1-C12
#print axioms Wave9Sovereign.Solution.C1_fourth_power_crt_allN_109_120
#print axioms Wave9Sovereign.Solution.C2_fourth_power_beats_prime_ruzsa_p17
#print axioms Wave9Sovereign.Solution.C3_sixth_power_crt_allN_18_19
#print axioms Wave9Sovereign.Solution.C4_cubic_composite_91_allN_137_159
#print axioms Wave9Sovereign.Solution.C5_fermat_prime_oriented_chain
#print axioms Wave9Sovereign.Solution.C6_r4_allN_le_4_div_7_plus_16
#print axioms Wave9Sovereign.Solution.C7_dflow_exact_plateaus
#print axioms Wave9Sovereign.Solution.C8_exact_corners2d_z7
#print axioms Wave9Sovereign.Solution.C9_corners_crt_supermultiplicative
#print axioms Wave9Sovereign.Solution.C10_odd_order_ss_iff_eqne
#print axioms Wave9Sovereign.Solution.C11_dihedral_three_way_chasm_all_m
#print axioms Wave9Sovereign.Solution.C12_nonabelian_classification
