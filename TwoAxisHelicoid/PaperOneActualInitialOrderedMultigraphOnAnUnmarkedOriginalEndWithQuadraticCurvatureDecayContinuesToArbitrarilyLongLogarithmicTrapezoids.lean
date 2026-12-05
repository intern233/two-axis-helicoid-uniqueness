import TwoAxisHelicoid.PaperQuadraticCurvatureControlAtInfinityForcesUniformLogarithmicContinuationAtEveryOriginalMaterialPointCloseToAFlatSheetOverTheSamePlanarProjection
import TwoAxisHelicoid.PaperAnInitialOrderedMultigraphAndNearbyUniformLocalGraphicalContinuationGenerateArbitrarilyLongWholeMaterialTrapezoidsWithoutAnyPrescribedSecondSheetOrCutSector
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace
/-- An ordered initial flat graph continues over any finite stage of the CM logarithmic trapezoid, from actual quadratic curvature control at infinity. Only the initial central turns are used to test remoteness from the compact curvature core and the turn-separation bound. -/
theorem quadratic_curvature_decay_and_one_ordered_initial_multigraph_on_the_original_surface_force_arbitrarily_long_material_trapezoids
    (S : PaperSurface) {C A : ℝ} (c1 : 1 ≤ C) (a0 : 0 ≤ A)
    (decay : ∀ q : S.carrier, A ≤ ‖coordinateToEuclidean (S.position q)‖ →
      ‖coordinateToEuclidean (S.position q)‖*surfaceCurvatureScale S.position q ≤ C) :
    ∃ C₁bar : ℝ, 1 ≤ C₁bar ∧ ∀ {M_sh : ℝ}, 1 ≤ M_sh → ∃ B_uts : ℝ, 0 < B_uts ∧
    ∀ {y : S.carrier} {s R_loc t C₂ x_0 x_right ε : ℝ} {N : ℕ}
    (_hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (_hs : 0 < s) (_hε : ε ≤ 1/1000)
    (_hC₂ : 8 ≤ C₂) (_ht : 0 < t) (_hRloc : 64*C₂*t<R_loc)
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_gV : ℂ → S.carrier} {u_g : ℂ → ℝ},
    let Ω := almostFlatLogRegion (s/4) (R_loc/(2*C₂)) (-(2*Real.pi*(N:ℝ))) N
    ∀ (_orth : ∀v w,T_sc v ⬝ᵥ T_sc w=v ⬝ᵥ w)
    (_graph : ∀z∈Ω,T_sc (S.position (Ψ_gV z)-S.position y)=logarithmicGraph u_g z)
    (_smooth : SublinearSepMinimalGraph u_g Ω)
    (_slope : ∀z∈Ω,‖utsMgSlope u_g z‖≤ε)
    (_htGraph : ∀z∈Ω,|u_g z| ≤ 3*s+ε*Real.exp z.re)
    (_ordered : ∀z∈Ω,z+logarithmicGraphStep∈Ω → sublinearSepSeparation u_g z<0)
    (_hxlo : Real.log (100*s) ≤ x_0) (_hxx : x_0<x_right) (_hxhi : x_right≤Real.log (t/4))
    (_base : ∀x∈Icc x_0 x_right,-sublinearSepSeparation u_g ((x:ℂ)+(-(3*Real.pi):ℂ)*I)≤B_uts*Real.exp x)
    (_far : ∀z∈Ω,x_0≤z.re → z.re≤x_right → A+Real.exp z.re/2≤‖coordinateToEuclidean (S.position (Ψ_gV z))‖)
    (k : ℕ),
    let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
    let c := pstarSCSlope M_sh
    let δ_EP : ℝ := 1 / (32000 * C₁bar)
    let Δφ : ℝ := δ_EP / 4
    let T_k : Set ℂ := {z : ℂ | x_0 ≤ z.re ∧ z.re ≤ x_right ∧
      -(2 * Real.pi * (N : ℝ) - 2) ≤ z.im ∧ z.im ≤ -Real.pi + (k : ℝ) * Δφ ∧
      z.im ≤ c * (z.re - x_0)}
    let U_k : Set ℂ := ⋃ w ∈ T_k, ball w δ_EP
    ∃ (Φ_k : ℂ → S.carrier) (u_k : ℂ → ℝ),
      (∀ z ∈ U_k, T_sc (S.position (Φ_k z) - S.position y) = logarithmicGraph u_k z) ∧
      SublinearSepMinimalGraph u_k U_k ∧
      (∀ z ∈ U_k, z + logarithmicGraphStep ∈ U_k → sublinearSepSeparation u_k z < 0) ∧
      (∀ z ∈ U_k, z ∈ Ω_g → Φ_k z = Ψ_gV z ∧ u_k z = u_g z)  := by
  obtain ⟨δ,η,δp,ηp,extension⟩ := quadratic_curvature_decay_on_the_original_surface_forces_uniform_logarithmic_extension_of_every_nearby_material_sheet_over_the_same_foot_as_an_actual_flat_graph S c1 a0 decay
  let Cb := 1+1/δ+1/η
  have cb : 1 ≤ Cb := by dsimp only [Cb]; have := one_div_pos.mpr δp; have := one_div_pos.mpr ηp; linarith
  have cbp := lt_of_lt_of_le zero_lt_one cb
  have mδ : 1 ≤ Cb*δ := by
    have := one_div_pos.mpr ηp
    apply (div_le_iff₀ δp).mp
    dsimp only [Cb]; linarith
  have mη : 1 ≤ Cb*η := by
    have := one_div_pos.mpr δp
    apply (div_le_iff₀ ηp).mp
    dsimp only [Cb]; linarith
  have δle : 1/(32000*Cb) ≤ δ := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mδ])
  have ηle : 1/(40000000*Cb) ≤ η := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mη])
  refine ⟨Cb,cb,?_⟩
  intro M hM
  obtain ⟨Nα,Nαlo,rot⟩ := pstar_log_gradient_wide_rotated_neg (pstar_SC_alpha_pos (zero_le_one.trans hM))
  let F := pstarSCDepthFactor M Nα (1/(64000*Cb))
  have fp : 0<F := pstarSCDepthFactor_pos hM Nαlo
  let B := 1/(40000000*Cb)/F
  have bp : 0<B := by dsimp only [B];positivity
  have bs : F*B≤1/(40000000*Cb) := by dsimp only [B];apply le_of_eq;field_simp [fp.ne']
  refine ⟨B,bp,?_⟩
  intro y s R t C₂ x₀ xr ε N hN hs hε hc₂ ht hr T ψ u Ω ortho graph gm slope height ordered xlo xlt xhi base far k
  let _ : T2Space S.carrier := S.closedEmbedding.isEmbedding.t2Space
  apply the_full_material_logarithmic_trapezoid_is_generated_from_one_initial_ordered_multigraph_and_uniform_local_graphical_continuation_alone (Y:=S.position) hN hs hε hc₂ cb hM Nαlo ht hr S.physicalInducedMetric id y rfl S.closedEmbedding.isEmbedding S.smooth (fun _ _ _ => rfl) S.regular_charts ortho graph gm height ordered rot xlo xlt xhi bp.le bs base _ k
  intro w p H wxlo wxhi j b hb proj near
  have same : Complex.exp b=Complex.exp w := by
    dsimp only [b,logarithmicGraphStep]
    rw [Complex.exp_sub,Complex.ofReal_natCast,Complex.exp_nat_mul,show Complex.exp (2*Real.pi*I)=1 from Complex.exp_two_pi_mul_I,one_pow,div_one]
  have re : b.re=w.re := by simp [b,logarithmicGraphStep]
  have bgr := graph b hb
  have d : dist (coordinateToEuclidean (S.position p)) (coordinateToEuclidean (S.position (ψ b))) = |H-u b| := by
    rw [dist_eq_norm,←map_sub,←pstar_orth_norm_eq T ortho]
    have sub : T (S.position p-S.position (ψ b))=T (S.position p-S.position y)-T (S.position (ψ b)-S.position y) := by rw [←map_sub];congr 1;abel
    rw [sub,show T (S.position p-S.position y)=_ from proj,bgr]
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [coordinateToEuclidean_apply,EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,logarithmicGraph,same]
  have op : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
  obtain ⟨φ,v,atp,_,gr,mg,_,_⟩ := extension op gm.smooth ortho graph same hb ((slope b hb).trans hε) p (congrFun proj 0) (congrFun proj 1) (far b hb (re.symm ▸ wxlo) (re.symm ▸ wxhi)) (by dsimp only [Function.comp_apply];rw [d,re];exact near.trans (mul_le_mul_of_nonneg_right ηle (Real.exp_pos _).le))
  have incl : ball w (1/(32000*Cb)) ⊆ ball w δ := Metric.ball_subset_ball δle
  exact ⟨φ,v,atp,fun z hz=>gr z (incl hz),⟨fun z hz=>mg.smooth z (incl hz),fun z hz=>mg.minimal z (incl hz),fun z hz=>mg.gradient z (incl hz)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_and_one_ordered_initial_multigraph_on_the_original_surface_force_arbitrarily_long_material_trapezoids
