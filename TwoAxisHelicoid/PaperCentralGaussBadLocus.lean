import TwoAxisHelicoid.PaperActualCentralGaussCone

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

/-- A cone bound is needed only where the selected Gauss modulus exceeds its
finite-boundary bound. The bad set is defined intrinsically in height coordinates. -/
theorem actual_gauss_bound_of_bad_locus_in_cone {X : ℂ→Fin 3→ℝ} {V : Set ℂ}
    {A B b m : ℝ} (direct : Bool) (op : IsOpen V) (Ap : 0≤A) (Bp : 0≤B) (mp : 0≤m)
    (H : ∀ z∈closure V, ∀ i,HarmonicAt (fun w=>X w i) z)
    (C : ∀ z∈closure V,ConformalCoordinateDerivatives X z)
    (height : ∀ z∈closure V,(fun w=>X w 2)=ᶠ[𝓝 z] fun w=>w.re+b)
    (badCone : ∀ z∈V,m<Real.log ‖centralGaussSide direct X z‖ →
      centralHorizontalSquare X z≤(A+B*‖z‖)^2)
    (edge : ∀ z∈frontier V,Real.log ‖centralGaussSide direct X z‖≤m)
    {a : ℂ} (ha : a∈V) : Real.log ‖centralGaussSide direct X a‖≤m+8*B^2 := by
  let f:=fun z=>Real.log ‖centralGaussSide direct X z‖
  let U:=V∩{z|m<f z}
  have sub : U⊆V := inter_subset_left
  have incl:=closure_mono sub
  have cf {z : ℂ} (zV : z∈closure V) : ContinuousAt f z := by
    obtain ⟨an,nz⟩:=normalized_height_gauss_side_analytic_ne_zero direct (H z zV) (C z zV) (height z zV)
    exact an.continuousAt.norm.log (norm_ne_zero_iff.mpr nz)
  have uop : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (op.mem_nhds hz.1) ((cf (subset_closure hz.1)).eventually_const_lt hz.2)
  by_cases good : f a≤m
  · exact good.trans (by nlinarith [sq_nonneg B])
  have ua : a∈U := ⟨ha,lt_of_not_ge good⟩
  apply actual_central_gauss_side_cone_bound direct uop Ap Bp mp
    (fun z hz=>H z (incl hz)) (fun z hz=>C z (incl hz)) (fun z hz=>height z (incl hz)) _ _ ua
  · intro z hz
    by_contra! ex
    have cj:=centralHorizontalSquare_analytic (H z (incl hz) 0) (H z (incl hz) 1)
    have other : ContinuousAt (fun w : ℂ=>(A+B*‖w‖)^2) z := by fun_prop
    have near := other.eventually_lt cj.continuousAt ex
    obtain ⟨w,wu,viol⟩:=((mem_closure_iff_frequently.mp hz).and_eventually near).exists
    exact viol.not_ge (badCone w wu.1 wu.2)
  · intro z hz
    by_cases inside : z∈V
    · change f z≤m
      by_contra! ex
      apply hz.2
      rw [uop.interior_eq]
      exact ⟨inside,ex⟩
    · apply edge
      exact ⟨incl hz.1,by simpa [op.interior_eq] using inside⟩

end
end TwoAxisHelicoid.Paper
