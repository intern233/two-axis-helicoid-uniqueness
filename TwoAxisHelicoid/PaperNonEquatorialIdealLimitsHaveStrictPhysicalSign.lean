import TwoAxisHelicoid.PaperDenseIdealLabelsHaveDefiniteNonEquatorialDirectionsAndActualTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A genuinely non-equatorial cluster direction has strict signed height
at each strictly signed ideal label, from the original one-sided estimates. -/
theorem nonequatorial_material_direction_of_sublinear_wrong_height_has_strict_sign
    {Y:Type*} (X:Y→E3) (D:Y→ℂ) (m:E3) (u:ℂ) (sign:ℝ) {q:ℕ→Y} {v:E3}
    (ang:Tendsto (D ∘ q) atTop (𝓝 u)) (far:Tendsto (fun i=>‖X (q i)‖) atTop atTop)
    (dir:Tendsto (fun i=>‖X (q i)‖⁻¹ • X (q i)) atTop (𝓝 v)) (nz:inner ℝ v m≠0)
    (height:∀ε:ℝ,0<ε →
      (sign<0→∃δ>0,∃B>0,∀p:Y,B≤‖X p‖→dist (D p) u<δ→ inner ℝ (X p) m≤ε*‖X p‖) ∧
      (0<sign→∃δ>0,∃B>0,∀p:Y,B≤‖X p‖→dist (D p) u<δ→ -(ε*‖X p‖)≤ inner ℝ (X p) m)) :
    (sign<0→ inner ℝ v m<0) ∧ (0<sign→0< inner ℝ v m) := by
  have lim:Tendsto (fun i=>inner ℝ (‖X (q i)‖⁻¹ • X (q i)) m) atTop (𝓝 (inner ℝ v m)):=dir.inner (tendsto_const_nhds (x:=m))
  constructor
  · intro neg
    by_contra! nonneg
    have hp:0< inner ℝ v m:=lt_of_le_of_ne nonneg nz.symm
    let ε:=inner ℝ v m/2
    have ep:0<ε:=half_pos hp
    obtain ⟨δ,dp,B,_,bound⟩:=(height ε ep).1 neg
    have ev:∀ᶠ i:ℕ in atTop,inner ℝ (‖X (q i)‖⁻¹ • X (q i)) m≤ε:=by
      filter_upwards [Metric.tendsto_nhds.mp ang δ dp,far.eventually_ge_atTop B,far.eventually_gt_atTop 0] with i near big pos
      rw [real_inner_smul_left,←div_eq_inv_mul,div_le_iff₀ pos]
      exact bound _ big near
    have contra:=le_of_tendsto lim ev
    dsimp [ε] at contra;linarith
  · intro pos
    by_contra! nonpos
    have hp:inner ℝ v m<0:=lt_of_le_of_ne nonpos nz
    let ε:= -(inner ℝ v m)/2
    have ep:0<ε:=half_pos (neg_pos.mpr hp)
    obtain ⟨δ,dp,B,_,bound⟩:=(height ε ep).2 pos
    have ev:∀ᶠ i:ℕ in atTop, -ε≤ inner ℝ (‖X (q i)‖⁻¹ • X (q i)) m:=by
      filter_upwards [Metric.tendsto_nhds.mp ang δ dp,far.eventually_ge_atTop B,far.eventually_gt_atTop 0] with i near big po
      rw [real_inner_smul_left,←div_eq_inv_mul,le_div_iff₀ po,neg_mul]
      exact bound _ big near
    have contra:=ge_of_tendsto lim ev
    dsimp [ε] at contra;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonequatorial_material_direction_of_sublinear_wrong_height_has_strict_sign
