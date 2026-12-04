import TwoAxisHelicoid.PaperOriginalRadialExhaustion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold ENNReal TwoAxisHelicoid.PlateauOperators

/-- Quadratic physical area growth suffices for the given induced complex structure to fill its annular end. -/
theorem paper_construction_2_9_part_2_of_quadratic_area (s:PaperSurface) {M:Set E3} (hs:s.image=M)
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    {C:ℝ} (cp:0<C) (area:∀R:ℝ,1≤R→
      s.physicalRiemannianArea {q|‖coordinateToEuclidean (s.position q)‖≤R}≤ENNReal.ofReal (C*R^2)):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let u:=s.physicalLogRadius
  let X:=coordinateToEuclidean ∘ s.position
  let μ:=s.physicalRiemannianArea
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  have pos(q:s.carrier):0≤u q:=Real.log_nonneg (by change 1≤1+‖X q‖^2;linarith [sq_nonneg (‖X q‖)])
  apply paper_construction_2_9_part_2_of_shell_energies s hs normal hS u s.physical_log_radius_smooth pos s.physical_log_radius_exhausts (C:=4*C*Real.exp 1)
  intro n
  let A: Set s.carrier:={q|(n:ℝ)≤u q ∧ u q<(n:ℝ)+1}
  let R:=Real.sqrt (Real.exp ((n:ℝ)+1))
  have hR: R^2=Real.exp ((n:ℝ)+1):=Real.sq_sqrt (Real.exp_pos _).le
  have r1:1≤R:=by
    have ep:1≤Real.exp ((n:ℝ)+1):=Real.one_le_exp (by positivity)
    nlinarith [Real.sqrt_nonneg (Real.exp ((n:ℝ)+1))]
  have eq(q:s.carrier):Real.exp (u q)=1+‖X q‖^2:=Real.exp_log (by positivity)
  have inside:A⊆{q|‖X q‖≤R}:=by
    intro q h
    have hi:=Real.exp_lt_exp.mpr h.2;rw [eq] at hi
    change ‖X q‖≤R
    nlinarith [norm_nonneg (X q)]
  have bound(q:s.carrier)(hq:q∈A):normGradSqFun s.physicalInducedMetric u q≤4*(Real.exp (n:ℝ))⁻¹:=by
    have lo:=Real.exp_le_exp.mpr hq.1;rw [eq] at lo
    exact (s.physical_log_radius_gradient_bound q).trans (by
      rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) lo) (by norm_num))
  have am:MeasurableSet A:=(measurableSet_le measurable_const s.physical_log_radius_smooth.continuous.measurable).inter
    (measurableSet_lt s.physical_log_radius_smooth.continuous.measurable measurable_const)
  let b:=4*(Real.exp (n:ℝ))⁻¹
  have bn:0≤b:=by dsimp [b];positivity
  calc
    _ ≤ ∫⁻q in A,ENNReal.ofReal b ∂μ:=setLIntegral_mono' am (fun q hq=>ENNReal.ofReal_le_ofReal (bound q hq))
    _ = ENNReal.ofReal b*μ A:=by simp
    _ ≤ ENNReal.ofReal b*ENNReal.ofReal (C*R^2):=mul_le_mul_right ((measure_mono inside).trans (area R r1)) _
    _ = _:=by
      rw [←ENNReal.ofReal_mul bn,hR,Real.exp_add]
      congr 1
      dsimp only [b]
      field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_quadratic_area
