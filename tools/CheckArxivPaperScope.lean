import TwoAxisHelicoid.CertifiedPositionalDiskConclusion
import TwoAxisHelicoid.LeftProductLiteralError
import TwoAxisHelicoid.ManuscriptGaussHeightMetric
import TwoAxisHelicoid.ManuscriptSigmaZetaNormalizations
import TwoAxisHelicoid.OriginalHorizontalRuling
import TwoAxisHelicoid.OriginalPeriodFiveRegions
import TwoAxisHelicoid.PdfPeriodRows
import TwoAxisHelicoid.PositionalDoublePoleEndGraph
import TwoAxisHelicoid.UnmarkedHeightEndDifferential
import TwoAxisHelicoidPaper
import TwoAxisHelicoid.PaperSphereTheorem15
import TwoAxisHelicoid.PaperModelIntegralFormula
import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import TwoAxisHelicoid.ManuscriptFEndpointEnclosures
import TwoAxisHelicoid.ManuscriptExactRootBox
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-!
# arXiv submission scope gate for `arxiv-submission_2026.12.03`

This independent kernel gate verifies every closed main theorem, explicit model
formula, and Section 11 `cited as the proof` numerical certificate within the
formalized scope of the accompanying arXiv paper (`paper/two-axis-helicoid-uniqueness.tex`),
with the disclosure of five open or partial environments. They comprise
unconditional Theorem 1.2, Construction-Theorem 2.9(2)–(4), obtaining the end
used in Proposition 4.5, and Definition 8.1 and Lemma 8.2 in general genus.
Lemma 8.2(5) also has a remaining naturality problem on the general planar and
genus-one open domains for classes without a supplied embedded representative.

This gate supplements — and NEVER weakens or replaces — `tools/FinalPaperAcceptance.lean`,
which independently continues to require an unconditional `Paper.theorem_1_2 : Paper.Theorem12`.
-/

set_option autoImplicit false

open Set

-- Explicit model-formula targets (matching `FinalPaperAcceptance.lean`).
private def expectedModelDifferential : Prop :=
  AnalyticOnNhd ℂ TwoAxisHelicoid.Paper.paperPhi0 TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ ∧
  (∀ z v, v ∈ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 (z + v) = TwoAxisHelicoid.Paper.paperPhi0 z) ∧
  ∀ z, z ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 z ≠ 0 ∧
    HasFDerivAt TwoAxisHelicoid.Paper.X0global
      (TwoAxisHelicoid.nullRealDerivative (TwoAxisHelicoid.Paper.paperPhi0 z)) z

private def expectedModelIntegral : Prop :=
  AnalyticOnNhd ℂ TwoAxisHelicoid.Paper.paperPhi0 TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ ∧
  (∀ z, z ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    z - TwoAxisHelicoid.Paper.a0 ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    z + TwoAxisHelicoid.Paper.a0 ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 z = TwoAxisHelicoid.Paper.Phi0 z) ∧
  ∀ z, z ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    Nonempty (TwoAxisHelicoid.PiecewiseComplexPath TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ 1 z) ∧
    ∀ c : TwoAxisHelicoid.PiecewiseComplexPath TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ 1 z,
      TwoAxisHelicoid.Paper.X0global z = fun j =>
        (c.integral (fun w => TwoAxisHelicoid.Paper.paperPhi0 w j)).re

-- Explicit Section 11 (`cited as the proof` + zero uniqueness) exact targets.
private def expectedLemma11_3 : Prop :=
  ((-48 / 10 ^ 10 : ℝ) < TwoAxisHelicoid.ellipticFReal (70945978 / 100000000) / Real.pi ^ 2 ∧
    TwoAxisHelicoid.ellipticFReal (70945978 / 100000000) / Real.pi ^ 2 < -47 / 10 ^ 10 ∧
    (-47 / 10 ^ 10 : ℝ) < 0) ∧
  (0 < (139 / 10 ^ 10 : ℝ) ∧
    (139 / 10 ^ 10 : ℝ) < TwoAxisHelicoid.ellipticFReal (70945980 / 100000000) / Real.pi ^ 2 ∧
    TwoAxisHelicoid.ellipticFReal (70945980 / 100000000) / Real.pi ^ 2 < 140 / 10 ^ 10)

private def expectedLemma11_4 : Prop :=
  ∀ {t : ℝ}, ((1 / 8) : ℝ) ≤ t → t ≤ ((17 / 20) : ℝ) →
    (3 / 10000 : ℝ) < TwoAxisHelicoid.actualPeriodAlong t

private def expectedLemma11_5 : Prop :=
  ∀ {t : ℝ}, ((9 / 10) : ℝ) ≤ t → t ≤ ((7 / 5) : ℝ) →
    TwoAxisHelicoid.actualPeriodAlong t < (-1 / 25 : ℝ)

private def expectedLemma11_6_deriv : Prop :=
  ∀ {t : ℝ}, (17 / 20 : ℝ) ≤ t → t ≤ (9 / 10 : ℝ) →
    deriv TwoAxisHelicoid.actualPeriodAlong t < -1

private def expectedLemma11_6_strictAnti : Prop :=
  StrictAntiOn TwoAxisHelicoid.actualPeriodAlong (Icc (17 / 20 : ℝ) (9 / 10))

private def expectedLemma11_7_vertical : Prop :=
  ∀ {t : ℝ}, (7 / 5 : ℝ) ≤ t → t ≤ (141 / 100 : ℝ) →
    (1 / 20 : ℝ) < (TwoAxisHelicoid.thetaG t (9 / 10)).re

private def expectedLemma11_7_period : Prop :=
  ∀ {t a : ℝ}, (7 / 5 : ℝ) ≤ t → t ≤ (141 / 100 : ℝ) →
    (9 / 10 : ℝ) ≤ a → a ≤ 1 →
    TwoAxisHelicoid.thetaHorizontalPeriod t a < -7 / 5

private def expectedDefThm11_8 : Prop :=
  ∃! t : ℝ, t ∈ Ioo (0 : ℝ) TwoAxisHelicoid.ellipticVerticalUpper ∧
    TwoAxisHelicoid.originalPeriodAlong t = 0

private def expectedDefLemma11_9 : Prop :=
  TwoAxisHelicoid.originalPeriodAlong TwoAxisHelicoid.rootTLower ∈ Ioo (63 / 10 ^ 13 : ℝ) (64 / 10 ^ 13) ∧
  TwoAxisHelicoid.originalPeriodAlong TwoAxisHelicoid.rootTUpper ∈ Ioo (-37 / 10 ^ 13 : ℝ) (-36 / 10 ^ 13)

private def expectedLemma11_10 : Prop :=
  ∀ {t : ℝ}, t ∈ Icc (TwoAxisHelicoid.rootTLower : ℝ) TwoAxisHelicoid.rootTUpper →
    TwoAxisHelicoid.verticalA t ∈
      Icc (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ)
        (4409686737857433550400689051219 / 7427640235712281649394745344000)

private def expectedThm12OfBB : Prop :=
  TwoAxisHelicoid.Paper.BernsteinBreinerAsymptoticHelicoid → TwoAxisHelicoid.Paper.Theorem12

/- Historical Lean names printed by the baseline manuscript in its introduction,
Section 11 and Appendix A. The gate imports the owners of the historically cited names and looks them up by full name. The three short field labels are resolved to structure projections. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let project : Array Name := #[
    `TwoAxisHelicoid.CertificateSemantics.actual_period_on_original_rows,
    `TwoAxisHelicoid.ClosedPeriodParameters,
    `TwoAxisHelicoid.GaussZeroPoleData,
    `TwoAxisHelicoid.GeometricDoublePoleEnd,
    `TwoAxisHelicoid.HasCompactComplementC1Graph,
    `TwoAxisHelicoid.HasCompactComplementC1Graph.round_exterior,
    `TwoAxisHelicoid.HasHelicoidC1End.exists_compact_cap_fixing_core,
    `TwoAxisHelicoid.ManuscriptC1Surface,
    `TwoAxisHelicoid.OneSidedEmbeddedMinimalDiskEstimate,
    `TwoAxisHelicoid.OriginalHelicoidAxes,
    `TwoAxisHelicoid.OriginalSmoothHelicoid,
    `TwoAxisHelicoid.OriginalSmoothHelicoid.HasManuscriptGraph,
    `TwoAxisHelicoid.OriginalSmoothHelicoid.no_nonzero_screw_step,
    `TwoAxisHelicoid.PeriodHypotheses.derivative,
    `TwoAxisHelicoid.PeriodHypotheses.negative,
    `TwoAxisHelicoid.PeriodHypotheses.positive,
    `TwoAxisHelicoid.PublishedFiniteOneEndDifferentialGeometry,
    `TwoAxisHelicoid.PublishedMarkedEmbeddedHelicoidExample,
    `TwoAxisHelicoid.RhombicHelicoidIntersectionPrinciple,
    `TwoAxisHelicoid.TwoAxisNullDifferential,
    `TwoAxisHelicoid.actualPeriodAlong,
    `TwoAxisHelicoid.actualPeriodAlong_deriv_lt_neg_one_middle,
    `TwoAxisHelicoid.actualPeriodAlong_eq_dual,
    `TwoAxisHelicoid.actualPeriodAlong_left_lower_bound,
    `TwoAxisHelicoid.actualPeriodAlong_negative_compact,
    `TwoAxisHelicoid.actualPeriodAlong_positive_compact,
    `TwoAxisHelicoid.actualPeriodAlong_positive_left,
    `TwoAxisHelicoid.actualPeriodAlong_right_certificate,
    `TwoAxisHelicoid.actualPeriodAlong_strictAntiOn_middle,
    `TwoAxisHelicoid.actual_dual_comparison_factorization,
    `TwoAxisHelicoid.actual_embedded_integer_branch_cap_arf,
    `TwoAxisHelicoid.actual_right_parameters_in_rectangle,
    `TwoAxisHelicoid.analytic_integer_spin_section_finrank,
    `TwoAxisHelicoid.axisClosedRegularOmega_integral,
    `TwoAxisHelicoid.axisRuledHelicoid,
    `TwoAxisHelicoid.axisSpatialNormalization,
    `TwoAxisHelicoid.capAmbientSpinQuadratic,
    `TwoAxisHelicoid.certifiedTorusImmersion,
    `TwoAxisHelicoid.coordinateData_eq_original,
    `TwoAxisHelicoid.dualProductIntegrand_factor,
    `TwoAxisHelicoid.dualThetaA_eq_product,
    `TwoAxisHelicoid.ellipticCriticalT,
    `TwoAxisHelicoid.ellipticFReal,
    `TwoAxisHelicoid.ellipticFReal_neg_iff,
    `TwoAxisHelicoid.ellipticFReal_pos_iff,
    `TwoAxisHelicoid.ellipticFReal_positive_coefficient_series,
    `TwoAxisHelicoid.ellipticFReal_strictMono_of_pos,
    `TwoAxisHelicoid.ellipticF_eq_ellipticFReal,
    `TwoAxisHelicoid.ellipticVerticalUpper,
    `TwoAxisHelicoid.euclideanHelicoidNormalMap_infDist,
    `TwoAxisHelicoid.euclideanHelicoid_distance_lt_one_iff,
    `TwoAxisHelicoid.existsUnique_actual_common_period_full_domain,
    `TwoAxisHelicoid.existsUnique_ellipticFReal_root,
    `TwoAxisHelicoid.existsUnique_originalPeriodAlong_zero_full_domain,
    `TwoAxisHelicoid.existsUnique_thetaG_zero_full_domain,
    `TwoAxisHelicoid.exists_oriented_null_gauss_data,
    `TwoAxisHelicoid.gauss_log_coefficients_real,
    `TwoAxisHelicoid.gauss_log_differential_principal_parts,
    `TwoAxisHelicoid.gauss_map_complete_integer_classification,
    `TwoAxisHelicoid.general_thin_tube_lemma_4_3,
    `TwoAxisHelicoid.halfPeriodPositiveCoefficient_bounds,
    `TwoAxisHelicoid.harmonic_integer_axis_parameter_by_equal_angle_contact,
    `TwoAxisHelicoid.harmonic_meromorphic_oriented_integer_data,
    `TwoAxisHelicoid.helicoidGraphGradientNorm,
    `TwoAxisHelicoid.helicoidGraphGradientNorm_le_of_angle,
    `TwoAxisHelicoid.helicoidNormalMap,
    `TwoAxisHelicoid.helicoidNormalMap_injective,
    `TwoAxisHelicoid.helicoid_jacobian_neg,
    `TwoAxisHelicoid.horizontal_line_axes_placement,
    `TwoAxisHelicoid.horizontal_line_tangent_to_ruling,
    `TwoAxisHelicoid.horizontal_period_centered,
    `TwoAxisHelicoid.horizontal_period_dual,
    `TwoAxisHelicoid.horizontal_schwarz_on_original_surface,
    `TwoAxisHelicoid.integerAxisPhase_total_increment,
    `TwoAxisHelicoid.integer_branch_one_by_contact_and_spin,
    `TwoAxisHelicoid.jacobiNome_eq_neg_exp,
    `TwoAxisHelicoid.jacobiProductError_factor,
    `TwoAxisHelicoid.jacobiRealE_at_q_pos,
    `TwoAxisHelicoid.jacobiRealE_half_q_lt_neg_q,
    `TwoAxisHelicoid.jacobiSmallCorrection_bound,
    `TwoAxisHelicoid.leftBeta_bounds,
    `TwoAxisHelicoid.leftBeta_mul_rootR,
    `TwoAxisHelicoid.leftComparisonPeriod_eq_chord,
    `TwoAxisHelicoid.leftComparisonPeriod_gt_seventy,
    `TwoAxisHelicoid.leftEpsilon_bounds,
    `TwoAxisHelicoid.leftKappa0_gt,
    `TwoAxisHelicoid.leftKappa_bounds,
    `TwoAxisHelicoid.leftKappa_eq_kappa0_sub_epsilon,
    `TwoAxisHelicoid.leftKappa_gt,
    `TwoAxisHelicoid.leftKappa_mul_nome_lt,
    `TwoAxisHelicoid.leftNome,
    `TwoAxisHelicoid.leftNome_lt_one_hundredth,
    `TwoAxisHelicoid.leftNome_lt_ten_neg_five,
    `TwoAxisHelicoid.leftPeriod_error_lt,
    `TwoAxisHelicoid.leftRootR_bounds,
    `TwoAxisHelicoid.left_product_error_bound,
    `TwoAxisHelicoid.left_product_literal_error_on_annulus,
    `TwoAxisHelicoid.line_approaching_helicoid_horizontal_or_vertical,
    `TwoAxisHelicoid.manuscript_ellipticF_endpoint_enclosures,
    `TwoAxisHelicoid.manuscript_exact_root_abscissa,
    `TwoAxisHelicoid.manuscript_from_general_finite_topology_end,
    `TwoAxisHelicoid.manuscript_gauss_height_line_element,
    `TwoAxisHelicoid.manuscript_root_endpoint_period_enclosures,
    `TwoAxisHelicoid.manuscript_sigma_zeta_normalizations,
    `TwoAxisHelicoid.manuscript_theorem_one_one,
    `TwoAxisHelicoid.marked_embedded_helicoid_example_proved,
    `TwoAxisHelicoid.marked_rhombic_helicoid_intersection,
    `TwoAxisHelicoid.normalized_helicoid_side_identity,
    `TwoAxisHelicoid.nullGauss,
    `TwoAxisHelicoid.nullGauss_vertical_half_turn,
    `TwoAxisHelicoid.null_gauss_conjugation,
    `TwoAxisHelicoid.null_gauss_neg_product,
    `TwoAxisHelicoid.null_gauss_zero_pole_data,
    `TwoAxisHelicoid.originalPeriodAlong,
    `TwoAxisHelicoid.originalPeriodAlong_eq_actual,
    `TwoAxisHelicoid.originalPeriodAlong_zero_global_simple,
    `TwoAxisHelicoid.originalSigmaPeriod_re_eq_horizontal,
    `TwoAxisHelicoid.original_axes_meet_before_compactification,
    `TwoAxisHelicoid.original_exterior_of_closed_ball_connected,
    `TwoAxisHelicoid.original_graph_poles_cap_and_index,
    `TwoAxisHelicoid.original_horizontal_line_equals_ruling,
    `TwoAxisHelicoid.original_one_one_from_published_curvature,
    `TwoAxisHelicoid.original_one_one_from_published_finite_end,
    `TwoAxisHelicoid.original_one_period_on_punctured_torus,
    `TwoAxisHelicoid.original_sigma_period_five_regions,
    `TwoAxisHelicoid.periodic_actual_primitive_period_equations,
    `TwoAxisHelicoid.placed_manuscript_theorem_one_one,
    `TwoAxisHelicoid.positional_c1_graph_of_bounded_shape,
    `TwoAxisHelicoid.positional_double_pole_end_is_C1,
    `TwoAxisHelicoid.positional_one_one_from_disk_curvature,
    `TwoAxisHelicoid.product_linear_factor_imaginary,
    `TwoAxisHelicoid.rhombic_height_coefficient_classification,
    `TwoAxisHelicoid.rhombic_horizontal_fixed_iff_real,
    `TwoAxisHelicoid.rhombic_reciprocal_mem_iff,
    `TwoAxisHelicoid.rhombic_reflections_common_fixed_points,
    `TwoAxisHelicoid.rhombic_vertical_fixed_iff_imaginary,
    `TwoAxisHelicoid.rhombic_weierstrassP_conj,
    `TwoAxisHelicoid.rhombic_weierstrassP_critical_iff_of_pos,
    `TwoAxisHelicoid.rhombic_weierstrassP_eq_iff,
    `TwoAxisHelicoid.rhombic_weierstrassP_imaginary_le_one,
    `TwoAxisHelicoid.rhombic_weierstrassP_imaginary_real,
    `TwoAxisHelicoid.rhombic_weierstrassP_reciprocal,
    `TwoAxisHelicoid.rhombic_weierstrassP_strictAnti_to_one,
    `TwoAxisHelicoid.rhombic_weierstrassP_tendsto_top,
    `TwoAxisHelicoid.right_rectangle_horizontal_period_lt,
    `TwoAxisHelicoid.right_vertical_boundary_gt_one_twentieth,
    `TwoAxisHelicoid.rootTLower,
    `TwoAxisHelicoid.rootTUpper,
    `TwoAxisHelicoid.small_height_mem_vertical_domain,
    `TwoAxisHelicoid.spatialSimilaritySetoid,
    `TwoAxisHelicoid.spatial_similarity_iff_positive_scale_isometry,
    `TwoAxisHelicoid.spin_cap_parameters_and_gauss_divisor,
    `TwoAxisHelicoid.straight_axes_harmonic_torus_rhombic_reflections,
    `TwoAxisHelicoid.symmetric_height_normalized_root_and_simple,
    `TwoAxisHelicoid.thetaA,
    `TwoAxisHelicoid.thetaA_analyticAt_off_lattice,
    `TwoAxisHelicoid.thetaA_complex_period,
    `TwoAxisHelicoid.thetaA_conj,
    `TwoAxisHelicoid.thetaA_periodic,
    `TwoAxisHelicoid.thetaA_zero_iff_shift_lattice,
    `TwoAxisHelicoid.thetaEtaExpression_reciprocal,
    `TwoAxisHelicoid.thetaG,
    `TwoAxisHelicoid.thetaG_eq_jacobiRealE,
    `TwoAxisHelicoid.thetaG_eq_weierstrassP_of_pos,
    `TwoAxisHelicoid.thetaG_one_reciprocal_real,
    `TwoAxisHelicoid.thetaG_re_half_pos,
    `TwoAxisHelicoid.thetaG_re_smallVerticalUpper_neg,
    `TwoAxisHelicoid.thetaGauss,
    `TwoAxisHelicoid.thetaGauss_axis_midpoint_eq_I,
    `TwoAxisHelicoid.thetaGauss_axis_normSq,
    `TwoAxisHelicoid.thetaGauss_eq_I_mul_unrestricted,
    `TwoAxisHelicoid.thetaGauss_height_kernel_of_pos,
    `TwoAxisHelicoid.thetaGauss_height_sigma_of_pos,
    `TwoAxisHelicoid.thetaHorizontalPeriod,
    `TwoAxisHelicoid.thetaJet,
    `TwoAxisHelicoid.thetaLogSecond_eq_weierstrassP_add_eta_of_pos,
    `TwoAxisHelicoid.thetaSigmaKernel,
    `TwoAxisHelicoid.thetaSigmaKernel_eq_thetaA_of_pos,
    `TwoAxisHelicoid.thetaSigma_add_half,
    `TwoAxisHelicoid.thetaSigma_add_two,
    `TwoAxisHelicoid.thetaSigma_addition_of_pos,
    `TwoAxisHelicoid.thetaSigma_conj,
    `TwoAxisHelicoid.thetaSigma_reciprocal,
    `TwoAxisHelicoid.thetaSigma_zero_iff_lattice_of_pos,
    `TwoAxisHelicoid.thetaSpinor_multiplier_half,
    `TwoAxisHelicoid.thetaSpinor_period_two,
    `TwoAxisHelicoid.thetaSpinor_zero_iff,
    `TwoAxisHelicoid.thetaZeta_add_half_of_pos,
    `TwoAxisHelicoid.thetaZeta_add_two,
    `TwoAxisHelicoid.thetaZeta_add_vertical,
    `TwoAxisHelicoid.thetaZeta_conj,
    `TwoAxisHelicoid.thetaZeta_one,
    `TwoAxisHelicoid.thetaZeta_reciprocal,
    `TwoAxisHelicoid.torus_horizontal_periods_iff,
    `TwoAxisHelicoid.torus_two_reflections_rhombic_normalization,
    `TwoAxisHelicoid.unmarked_height_graph_gives_finite_end_differential,
    `TwoAxisHelicoid.unrestrictedGauss_periods_quantize,
    `TwoAxisHelicoid.verticalA,
    `TwoAxisHelicoid.verticalA_small_bounds,
    `TwoAxisHelicoid.verticalA_spec,
    `TwoAxisHelicoid.verticalA_unique,
    `TwoAxisHelicoid.vertical_line_in_helicoid_end_is_central,
    `TwoAxisHelicoid.vertical_schwarz_on_original_surface,
    `TwoAxisHelicoid.weierstrassTriple
  ]
  let mathlib : Array Name := #[
    `deriv,
    `tsum
  ]
  unless project.size == 204 && mathlib.size == 2 do
    throwError "Historical citation registry has an incorrect category count"
  let cited := project ++ mathlib
  unless cited.toList.eraseDups.length == 206 do
    throwError "Duplicate name in the historical citation registry"
  for name in cited do
    let some decl := env.find? name | throwError "Missing historical declaration {name}"
    unless decl.name == name do throwError "Historical name resolution mismatch at {name}"
    if decl.isUnsafe then throwError "Unsafe historical declaration {name}"
    logInfo m!"HISTORICAL_CITATION_FOUND {name}"
  logInfo m!"HISTORICAL_CITATIONS_PASSED project={project.size} mathlib={mathlib.size} total={cited.size}"

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mainGoal := mkConst `TwoAxisHelicoid.Paper.Theorem12

  -- 1. Negative controls: conditional Theorem 1.2 proofs must never count as closed Theorem 1.2.
  for proof in #[
      `TwoAxisHelicoid.Paper.theorem_1_2_of_bernstein_breiner,
      `TwoAxisHelicoid.Paper.theorem_1_2_of_two_lines_asymptotic,
      `TwoAxisHelicoid.Paper.theorem_1_2_given_asymptotic_helicoids,
      `TwoAxisHelicoid.Paper.theorem_1_2_of_two_axis_parts_2_3] do
    let some cinfo := env.find? proof
      | throwError "ARXIV_SCOPE_CONTROL_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ARXIV_SCOPE_UNSAFE: negative control {proof} is unsafe"
    let .thmInfo info := cinfo
      | throwError "ARXIV_SCOPE_CONTROL_MISSING: {proof}"
    let accepted ← liftTermElabM do Meta.isDefEq info.type mainGoal
    if accepted then
      throwError "ARXIV_SCOPE_CONTROL_FAILED: conditional or narrower {proof} passed as Theorem 1.2"
    logInfo m!"ARXIV_SCOPE_NEGATIVE_CONTROL_PASSED: {proof} is distinct from unconditional Theorem 1.2"

  -- Explicitly record unconditional Theorem 1.2 omission as disclosed in the Formal verification subsection.
  match env.find? `TwoAxisHelicoid.Paper.theorem_1_2 with
  | none =>
    logInfo "ARXIV_SCOPE_DISCLOSED_OMISSION: unconditional Paper.theorem_1_2 : Paper.Theorem12 is not formalized in this branch (see Formal verification and Appendix A)"
  | some _ =>
    logInfo "ARXIV_SCOPE_NOTE: Paper.theorem_1_2 is present"

  -- 2. All 11 closed main theorems (exact syntactic type, no extra premises, !isUnsafe, standard axioms).
  let closedChecks : Array (Name × Name) := #[
    (`TwoAxisHelicoid.Paper.corollary_1_3, `TwoAxisHelicoid.Paper.Corollary13),
    (`TwoAxisHelicoid.Paper.corollary_1_3_axis_reading, `TwoAxisHelicoid.Paper.Corollary13AxisReading),
    (`TwoAxisHelicoid.Paper.corollary_1_3_hw08, `TwoAxisHelicoid.Paper.Corollary13HW08),
    (`TwoAxisHelicoid.Paper.hw08_class_nonempty, `TwoAxisHelicoid.Paper.HW08ClassNonempty),
    (`TwoAxisHelicoid.Paper.remark_whw_scope, `TwoAxisHelicoid.Paper.RemarkWHWScope),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_1, `TwoAxisHelicoid.Paper.Theorem15Part1),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2, `TwoAxisHelicoid.Paper.Theorem15Part2),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2_sphere, `TwoAxisHelicoid.Paper.Theorem15Part2Sphere),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_3, `TwoAxisHelicoid.Paper.Theorem15Part3),
    (`TwoAxisHelicoid.original_annals_theorem_one_one, `TwoAxisHelicoid.OriginalPositionalTheoremOneOne),
    (`TwoAxisHelicoid.placed_original_annals_theorem_one_one, `TwoAxisHelicoid.PlacedPositionalJointTheoremOneOne)]
  for (proof, goal) in closedChecks do
    let some cinfo := env.find? proof
      | throwError "ARXIV_SCOPE_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ARXIV_SCOPE_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "ARXIV_SCOPE_NOT_THEOREM: {proof}"
    unless info.levelParams.isEmpty do
      throwError "ARXIV_SCOPE_UNIVERSE_MISMATCH: {proof} has level params {info.levelParams}"
    unless info.type.consumeMData == mkConst goal do
      throwError "ARXIV_SCOPE_WRONG_TYPE: {proof} : {info.type}; expected syntactically {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "ARXIV_SCOPE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ARXIV_SCOPE_CLOSED_CHECKED: {proof} : {goal}; axioms = {axioms}"

  -- 3. Both explicit model formulas, conditional Theorem 1.2 under [BB11a], and ten Section 11 checks: eight direct citations plus monotonicity and global uniqueness.
  let exactDefEqChecks : Array (Name × Name) := #[
    (`TwoAxisHelicoid.Paper.paper_model_holomorphic_differential, ``expectedModelDifferential),
    (`TwoAxisHelicoid.Paper.paper_model_integral_formula, ``expectedModelIntegral),
    (`TwoAxisHelicoid.Paper.theorem_1_2_of_bernstein_breiner, ``expectedThm12OfBB),
    (`TwoAxisHelicoid.manuscript_ellipticF_endpoint_enclosures, ``expectedLemma11_3),
    (`TwoAxisHelicoid.actualPeriodAlong_positive_compact, ``expectedLemma11_4),
    (`TwoAxisHelicoid.actualPeriodAlong_negative_compact, ``expectedLemma11_5),
    (`TwoAxisHelicoid.actualPeriodAlong_deriv_lt_neg_one_middle, ``expectedLemma11_6_deriv),
    (`TwoAxisHelicoid.actualPeriodAlong_strictAntiOn_middle, ``expectedLemma11_6_strictAnti),
    (`TwoAxisHelicoid.right_vertical_boundary_gt_one_twentieth, ``expectedLemma11_7_vertical),
    (`TwoAxisHelicoid.right_rectangle_horizontal_period_lt, ``expectedLemma11_7_period),
    (`TwoAxisHelicoid.existsUnique_originalPeriodAlong_zero_full_domain, ``expectedDefThm11_8),
    (`TwoAxisHelicoid.manuscript_root_endpoint_period_enclosures, ``expectedDefLemma11_9),
    (`TwoAxisHelicoid.manuscript_exact_root_abscissa, ``expectedLemma11_10)]
  for (proof, goal) in exactDefEqChecks do
    let some cinfo := env.find? proof
      | throwError "ARXIV_SCOPE_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ARXIV_SCOPE_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "ARXIV_SCOPE_NOT_THEOREM: {proof}"
    unless info.levelParams.isEmpty do
      throwError "ARXIV_SCOPE_UNIVERSE_MISMATCH: {proof} has level params {info.levelParams}"
    unless ← liftTermElabM (Meta.isDefEq info.type (mkConst goal)) do
      throwError "ARXIV_SCOPE_WRONG_TYPE: {proof} : {info.type}; expected defeq to {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "ARXIV_SCOPE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ARXIV_SCOPE_EXACT_CHECKED: {proof}; axioms = {axioms}"

  logInfo "ARXIV_PAPER_SCOPE_CHECK_PASSED: 11 closed main theorems, 2 model formulas, 4 negative controls, conditional [BB11a]=>1.2, and 10 Section 11 declarations (8 direct proof citations and 2 additional checks) verified with standard axioms only"
