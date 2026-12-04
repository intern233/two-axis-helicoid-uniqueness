import TwoAxisHelicoid.PaperIntrinsicAnalyticHeightPair
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

private def signedHeightPlaneHomeo (s : ℝ) (hs : s=1 ∨ s = -1) : ℂ ≃ₜ ℝ×ℝ where
  toFun z := (z.re,s*z.im)
  invFun q := (q.1:ℂ) + I*((s*q.2:ℝ):ℂ)
  left_inv z := by rcases hs with h|h <;> subst s <;> apply Complex.ext <;> simp
  right_inv q := by rcases hs with h|h <;> subst s <;> apply Prod.ext <;> simp
  continuous_toFun := continuous_re.prodMk (continuous_const.mul continuous_im)
  continuous_invFun := (continuous_ofReal.comp continuous_fst).add (continuous_const.mul (continuous_ofReal.comp (continuous_const.mul continuous_snd)))

theorem nonramified_signed_height_pair_is_local_coordinate {M : Type*} [TopologicalSpace M]
    (u v : M → ℝ) (q : M) (e : OpenPartialHomeomorph M ℂ) (src : q∈e.source) (s : ℝ) (hs : s=1 ∨ s = -1)
    (an : AnalyticAt ℂ (intrinsicComplexHeightPair u v s ∘ e.symm) (e q))
    (df : deriv (intrinsicComplexHeightPair u v s ∘ e.symm) (e q) ≠ 0) :
    IsLocalHomeomorphOn (fun p => (u p,v p)) {q} := by
  let f := intrinsicComplexHeightPair u v s ∘ e.symm
  let d := an.hasStrictDerivAt.hasStrictFDerivAt_equiv df
  let a := d.toOpenPartialHomeomorph f
  let b := (e.trans a).trans (signedHeightPlaneHomeo s hs).toOpenPartialHomeomorph
  apply IsLocalHomeomorphOn.mk
  intro p hp
  obtain rfl : p=q := hp
  refine ⟨b,⟨⟨src,d.mem_toOpenPartialHomeomorph_source⟩,mem_univ _⟩,?_⟩
  intro p bp
  have pp : p∈e.source := bp.1.1
  change (u p,v p) = ((intrinsicComplexHeightPair u v s (e.symm (e p))).re,s*(intrinsicComplexHeightPair u v s (e.symm (e p))).im)
  rw [e.left_inv pp,intrinsicComplexHeightPair_re,intrinsicComplexHeightPair_im]
  rcases hs with h|h <;> simp [h]

/-- When the physical height has nonzero real differential in a genuine
signed holomorphic height chart, the two original heights themselves
are local real coordinates at the prescribed point. -/
theorem noncritical_signed_height_pair_is_local_coordinate {M : Type*} [TopologicalSpace M]
    (u v : M → ℝ) (q : M) (e : OpenPartialHomeomorph M ℂ) (src : q∈e.source) (s : ℝ) (hs : s=1 ∨ s = -1)
    (an : AnalyticAt ℂ (intrinsicComplexHeightPair u v s ∘ e.symm) (e q))
    (reg : ∃ w : ℂ, fderiv ℝ (u ∘ e.symm) (e q) w ≠ 0) :
    IsLocalHomeomorphOn (fun p => (u p,v p)) {q} := by
  let f := intrinsicComplexHeightPair u v s ∘ e.symm
  let c := e q
  have df : deriv f c ≠ 0 := by
    intro zero
    have D := (an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have re := Complex.reCLM.hasFDerivAt.comp c D
    have eq : reCLM ∘ f = u ∘ e.symm := funext fun _ => intrinsicComplexHeightPair_re _ _ _ _
    obtain ⟨w,ne⟩ := reg
    apply ne
    rw [←eq,re.fderiv,ContinuousLinearMap.comp_apply]
    change ((w * deriv f c).re) = 0
    rw [zero,mul_zero,zero_re]
  exact nonramified_signed_height_pair_is_local_coordinate u v q e src s hs an df
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.noncritical_signed_height_pair_is_local_coordinate
