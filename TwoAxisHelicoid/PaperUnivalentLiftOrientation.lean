import TwoAxisHelicoid.PaperConformalDiskOrientation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Topology Metric
open scoped Topology ContDiff ComplexConjugate

/-- Choose a univalent holomorphic disk parameter for a genuinely conformal
lift and retain its exact image and real first-derivative speed pointwise.
The two possible choices differ only by reflection of the source disk. -/
theorem oriented_univalent_parameter_of_conformal_disk_lift {r:ℝ} (rp:0<r) {f:ℂ→ℂ}
    (sf:ContDiffOn ℝ ∞ f (ball 0 r)) (conf:∀ z∈ball (0:ℂ) r,IsConformalMap (fderiv ℝ f z))
    (inj:InjOn f (ball 0 r)) (base:f 0=0):
    ∃ T:ℂ→ℂ,AnalyticOnNhd ℂ T (ball 0 r) ∧ InjOn T (ball 0 r) ∧ T 0=0 ∧
      ∀ z∈ball (0:ℂ) r,∃ w∈ball (0:ℂ) r,T z=f w ∧ deriv T z=fderiv ℝ f w 1 := by
  have first {T:ℂ→ℂ}{z:ℂ}(diff:DifferentiableAt ℂ T z):deriv T z=fderiv ℝ T z 1:=by
    obtain ⟨d,h⟩:=differentiableAt_complex_iff_differentiableAt_real.mp diff
    exact complexOfReal_deriv d h
  have reflects {z:ℂ}(hz:z∈ball (0:ℂ) r):conj z∈ball (0:ℂ) r:=by
    simpa only [mem_ball_zero_iff,norm_conj] using hz
  rcases conformal_disk_change_is_holomorphic_up_to_reflection rp sf conf with h|h
  · exact ⟨f,h,inj,base,fun z hz=>⟨z,hz,rfl,first (h z hz).differentiableAt⟩⟩
  · refine ⟨f ∘ conj,h,inj.comp (fun _ _ _ _ e=>conjCLE.injective e) (fun _ hz=>reflects hz),by simpa only [comp_apply,map_zero] using base,?_⟩
    intro z hz
    refine ⟨conj z,reflects hz,rfl,?_⟩
    rw [first (h z hz).differentiableAt]
    have d:HasFDerivAt (f ∘ conj) ((fderiv ℝ f (conj z)).comp (conjCLE:ℂ→L[ℝ]ℂ)) z:=
      ((sf.contDiffAt (isOpen_ball.mem_nhds (reflects hz))).differentiableAt (by simp)).hasFDerivAt.comp z conjCLE.hasFDerivAt
    rw [d.fderiv]
    change fderiv ℝ f (conj z) (conj 1)=_
    rw [map_one]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_univalent_parameter_of_conformal_disk_lift
