import TwoAxisHelicoid.PaperCentralGaussBadLocus

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

/-- On a genuine end chart, the compact inner boundary needs no quantitative
bound as input. The function h may be either sign of conjugate height. -/
theorem exterior_actual_gauss_side_of_bad_locus_cone {X : ℂ→Fin 3→ℝ}
    {h : ℂ→ℝ} {R A B b m₀ : ℝ} (direct : Bool) (ch : Continuous h)
    (Ap : 0≤A) (Bp : 0≤B)
    (H : ∀ z : ℂ,R<‖z‖ → ∀ i,HarmonicAt (fun w=>X w i) z)
    (C : ∀ z : ℂ,R<‖z‖ → ConformalCoordinateDerivatives X z)
    (height : ∀ z : ℂ,R<‖z‖ → (fun w=>X w 2)=ᶠ[𝓝 z] fun w=>w.re+b)
    (badCone : ∀ z : ℂ,R<‖z‖ → 0<h z → m₀<Real.log ‖centralGaussSide direct X z‖ →
      centralHorizontalSquare X z≤(A+B*‖z‖)^2)
    (axis : ∀ z : ℂ,R<‖z‖ → h z=0 → Real.log ‖centralGaussSide direct X z‖≤m₀) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ z in Bornology.cobounded ℂ, 0<h z → Real.log ‖centralGaussSide direct X z‖≤M := by
  let r:=max 1 (R+1)
  have rr : R<r := lt_of_lt_of_le (by linarith : R<R+1) (le_max_right _ _)
  let f:=fun z=>Real.log ‖centralGaussSide direct X z‖
  have cf {z : ℂ} (hz : R<‖z‖) : ContinuousAt f z := by
    obtain ⟨an,nz⟩:=normalized_height_gauss_side_analytic_ne_zero direct (H z hz) (C z hz) (height z hz)
    exact an.continuousAt.norm.log (norm_ne_zero_iff.mpr nz)
  have circle : ContinuousOn f (sphere (0:ℂ) r) := fun z hz=>
    (cf (by simpa only [←mem_sphere.mp hz,dist_zero_right] using rr)).continuousWithinAt
  obtain ⟨K,ku⟩ := (isCompact_sphere (0:ℂ) r).bddAbove_image circle
  let m:=max 0 (max m₀ K)
  have mp : 0≤m := le_max_left _ _
  have mk : K≤m := (le_max_right _ _).trans (le_max_right _ _)
  have m0 : m₀≤m := (le_max_left _ _).trans (le_max_right _ _)
  let V:={z : ℂ | r<‖z‖ ∧ 0<h z}
  have vo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const ch)
  have inc : closure V ⊆ {z:ℂ|r≤‖z‖ ∧ 0≤h z} := closure_minimal
    (fun _ hz=>⟨hz.1.le,hz.2.le⟩) ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const ch))
  have edge (z : ℂ) (hz : z∈frontier V) : f z≤m := by
    have hcl:=inc hz.1
    by_cases eqr : ‖z‖=r
    · have sph : z∈sphere (0:ℂ) r := by simpa [mem_sphere] using eqr
      exact (ku (mem_image_of_mem f sph)).trans mk
    · have rlt : r<‖z‖ := lt_of_le_of_ne hcl.1 (Ne.symm eqr)
      have ax : h z=0 := by
        by_contra hn
        apply hz.2
        rw [vo.interior_eq]
        exact ⟨rlt,lt_of_le_of_ne hcl.2 (Ne.symm hn)⟩
      exact (axis z (rr.trans rlt) ax).trans m0
  refine ⟨m+8*B^2,by nlinarith [sq_nonneg B],?_⟩
  filter_upwards [eventually_cobounded_le_norm (E:=ℂ) (r+1)] with z hz
  intro zh
  have zV : z∈V := ⟨by linarith,zh⟩
  exact actual_gauss_bound_of_bad_locus_in_cone direct vo Ap Bp mp
    (fun w hw=>H w (rr.trans_le (inc hw).1)) (fun w hw=>C w (rr.trans_le (inc hw).1))
    (fun w hw=>height w (rr.trans_le (inc hw).1))
    (fun w hw bad=> badCone w (rr.trans hw.1) hw.2 (m0.trans_lt bad)) edge zV
end
end TwoAxisHelicoid.Paper
