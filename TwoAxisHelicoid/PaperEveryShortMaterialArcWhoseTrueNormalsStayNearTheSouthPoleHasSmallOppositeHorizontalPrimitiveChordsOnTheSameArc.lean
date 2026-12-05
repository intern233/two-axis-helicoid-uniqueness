import TwoAxisHelicoid.PaperAtEveryActualFiniteGaussPointTheOppositeHorizontalNullDerivativeHasSpeedOnePlusTheVerticalNormalTimesPhysicalSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff unitInterval NNReal

/-- Integrate the exact oriented normal factor along a continuously
parametrized curve whose actual rescaled position is Lipschitz. -/
theorem the_actual_opposite_horizontal_primitive_changes_little_on_a_physically_short_material_arc_with_south_polar_normals
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀ e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,
    let X:=fun w=>(e.symm w:E3)
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ e.symm
    ∀(K:ℂ→ℂ)(γ:C(unitInterval,ℂ))(a η:ℝ)(L:ℝ≥0),0<a → 0<η →
    LipschitzWith L (fun t=>a • X (γ t)) →
    (∀t:unitInterval,γ t∈e.target ∧ HasDerivAt K (nullHorizontalPlus (immersionComplexCoefficient Y (γ t))) (γ t) ∧
      N (X (γ t)) 2<1 ∧ 1+N (X (γ t)) 2≤η) →
    a*‖K (γ 1)-K (γ 0)‖≤4*η*(L:ℝ):=by
  let _:=T
  intro e he X Y K γ a η L ap ep lip along
  let F:=fun z=>a • K z
  let Z:=fun z=>a • X z
  have cont:Continuous (F ∘ γ):=continuous_iff_continuousAt.mpr (fun t=>
    ((continuousAt_const (y:=a)).smul (along t).2.1.continuousAt).comp γ.continuous.continuousAt)
  have loc(t:unitInterval):∀ᶠ w in 𝓝 (γ t),‖F w-F (γ t)‖≤(4*η)*dist (Z w) (Z (γ t)):=by
    obtain ⟨inside,der,low,normBound⟩:=along t
    obtain ⟨s,sp,dx,speed⟩:=the_true_opposite_horizontal_complex_differential_has_the_exact_vertical_normal_factor_in_physical_speed raw normal hT e he (γ t) inside low
    have rel:=a_small_complex_differential_in_a_regular_conformal_chart_has_small_local_physical_chords X K (γ t) sp ep dx.hasFDerivAt
      (der.hasFDerivAt.restrictScalars ℝ) (fun v=>(speed v).1) (fun v=>by
        change ‖v*nullHorizontalPlus (immersionComplexCoefficient Y (γ t))‖≤η*(s*‖v‖)
        rw [(speed v).2,(speed v).1]
        exact mul_le_mul_of_nonneg_right normBound (mul_nonneg sp.le (norm_nonneg _)))
    filter_upwards [rel] with w hw
    change ‖a • K w-a • K (γ t)‖≤(4*η)*dist (a • X w) (a • X (γ t))
    rw [←smul_sub,norm_smul,dist_smul₀,Real.norm_of_nonneg ap.le]
    linarith only [mul_le_mul_of_nonneg_left hw ap.le,mul_left_comm a (4*η) (dist (X w) (X (γ t)))]
  have est:=complex_observable_oscillation_along_a_material_path_of_bounded_physical_speed Z F γ (by positivity : 0≤4*η) cont lip loc
  change ‖a • K (γ 1)-a • K (γ 0)‖≤_ at est
  simpa only [←smul_sub,norm_smul,Real.norm_of_nonneg ap.le] using est
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_opposite_horizontal_primitive_changes_little_on_a_physically_short_material_arc_with_south_polar_normals
