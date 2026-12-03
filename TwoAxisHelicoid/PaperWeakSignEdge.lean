import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Metric
open scoped Topology

/-- On a compact vertical edge a holomorphic function real at its foot
has imaginary part bounded by a constant times the height. -/
theorem imaginary_height_on_vertical_edge {H : ℂ → ℂ} (x : ℝ) {r : ℝ} (rp : 0<r)
    (hol : ∀ t∈Icc 0 r, AnalyticAt ℂ H ((x:ℂ)+(t:ℂ)*I))
    (realFoot : (H x).im=0) :
    ∃ K : ℝ, 0≤K ∧ ∀ t∈Icc 0 r, |(H ((x:ℂ)+(t:ℂ)*I)).im|≤K*t := by
  let p := fun t : ℝ => (x:ℂ)+(t:ℂ)*I
  let f := fun t : ℝ => H (p t)
  have cc : Continuous p := by fun_prop
  have ac (t : ℝ) (ht : t∈Icc 0 r) : ContinuousAt (deriv H ∘ p) t :=
    (show ContinuousAt (deriv H) (p t) from (hol t ht).deriv.continuousAt).comp (show ContinuousAt p t from cc.continuousAt)
  obtain ⟨B,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => deriv H (p t)) (fun t ht => (ac t ht).continuousWithinAt)
  have der (t : ℝ) (ht : t∈Icc 0 r) : HasDerivAt f (I*deriv H (p t)) t := by
    have co : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := ofRealCLM.hasDerivAt
    have line : HasDerivAt p I t := by
      simpa only [p,one_mul] using (co.mul_const I).const_add (x:ℂ)
    exact ((hol t ht).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t line
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro t ht
  have m := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (der s hs).hasDerivWithinAt)
    (fun s hs => by simpa only [norm_mul,norm_I,one_mul] using (bd s hs).trans (le_abs_self B))
    (left_mem_Icc.mpr rp.le) ht
  have h := (Complex.abs_im_le_norm (f t-f 0)).trans m
  simpa only [f,p,Complex.ofReal_zero,zero_mul,add_zero,sub_im,realFoot,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using h

end TwoAxisHelicoid.Paper
