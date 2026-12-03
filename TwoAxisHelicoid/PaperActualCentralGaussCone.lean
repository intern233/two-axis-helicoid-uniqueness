import TwoAxisHelicoid.PaperActualCentralGaussBound

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

/-- A horizontal cone condition, measured in the physical height parameter,
bounds either actual logarithmic Gauss coordinate on the entire open region.
The additive radius A disappears in the limit. -/
theorem actual_central_gauss_side_cone_bound {X : ℂ→Fin 3→ℝ} {U : Set ℂ}
    {A B b m : ℝ} (direct : Bool) (op : IsOpen U) (Ap : 0≤A) (Bp : 0≤B) (mp : 0≤m)
    (H : ∀ z∈closure U, ∀ i,HarmonicAt (fun w=>X w i) z)
    (C : ∀ z∈closure U,ConformalCoordinateDerivatives X z)
    (height : ∀ z∈closure U,(fun w=>X w 2)=ᶠ[𝓝 z] fun w=>w.re+b)
    (radius : ∀ z∈closure U,centralHorizontalSquare X z≤(A+B*‖z‖)^2)
    (edge : ∀ z∈frontier U,Real.log ‖centralGaussSide direct X z‖≤m)
    {a : ℂ} (ha : a∈U) : Real.log ‖centralGaussSide direct X a‖≤m+8*B^2 := by
  let D:=A+B*‖a‖
  have estimate (L : ℝ) (lp : 0<L) :
      Real.log ‖centralGaussSide direct X a‖≤m+8*(D/L+B)^2 := by
    have h:=actual_central_gauss_side_disk_bound (R:=D+B*L) direct op ha lp mp
      (fun z hz=>H z hz.1) (fun z hz=>C z hz.1) (fun z hz=>height z hz.1) (by
        intro z hz
        apply (radius z hz.1).trans
        have dist_:=mem_closedBall.mp hz.2
        have norm_:=dist_triangle z a (0:ℂ)
        simp only [dist_zero_right] at norm_
        have pin : ‖z‖≤‖a‖+L := by linarith
        apply pow_le_pow_left₀ (add_nonneg Ap (mul_nonneg Bp (norm_nonneg _)))
        dsimp only [D]
        nlinarith [mul_le_mul_of_nonneg_left pin Bp]
      ) (fun z hz=>edge z hz.1)
    apply h.trans
    have Jp : 0≤centralHorizontalSquare X a := by
      unfold centralHorizontalSquare
      nlinarith [sq_nonneg (X a 0),sq_nonneg (X a 1)]
    have h1 : (8/L^2)*((D+B*L)^2-centralHorizontalSquare X a)≤(8/L^2)*(D+B*L)^2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have eqn : (8/L^2)*(D+B*L)^2=8*(D/L+B)^2 := by field_simp
    linarith
  have first : Tendsto (fun L : ℝ=>D/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun L : ℝ=>m+8*(D/L+B)^2) atTop (𝓝 (m+8*B^2)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((first.add (tendsto_const_nhds (x:=B))).pow 2)) :
      Tendsto (fun L : ℝ=>m+8*(D/L+B)^2) atTop (𝓝 (m+8*(0+B)^2)))
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl using estimate L hl

end
end TwoAxisHelicoid.Paper
