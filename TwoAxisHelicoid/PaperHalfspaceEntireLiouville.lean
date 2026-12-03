import Mathlib.Analysis.Complex.Harmonic.Liouville
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Bornology InnerProductSpace

/-- A positive harmonic function on the entire conformal plane is
constant. The negative exponential of its holomorphic primitive in
real-part coordinates is bounded in the closed unit disk. -/
theorem nonnegative_entire_harmonic_constant {h:ℂ→ℝ}
    (hh:∀ z,HarmonicAt h z) (pos:∀ z,0≤h z) (z w:ℂ):h z=h w := by
  obtain ⟨F,analytic,re⟩:=(show HarmonicOnNhd h univ from fun a _=>hh a).exists_analyticOnNhd_univ_re_eq
  let G:=fun a=>Complex.exp (-F a)
  have diff:Differentiable ℂ G:=Complex.differentiable_exp.comp (fun a=>(analytic a (mem_univ _)).differentiableAt.neg)
  have bd:IsBounded (range G):=by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1,?_⟩
    rintro _ ⟨a,rfl⟩
    dsimp only [G]
    rw [Complex.norm_exp,neg_re,show (F a).re=h a from congrFun re a]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pos a))
  have same:=congrArg norm (diff.apply_eq_apply_of_bounded bd z w)
  change ‖Complex.exp (-F z)‖=‖Complex.exp (-F w)‖ at same
  rw [Complex.norm_exp,Complex.norm_exp,neg_re,neg_re] at same
  have sr : (F z).re=(F w).re := neg_injective (Real.exp_injective same)
  exact (congrFun re z).symm.trans (sr.trans (congrFun re w))

/-- The image of an entire harmonic cover lying in one open halfspace
is contained in a single level plane of its defining linear functional. -/
theorem halfspace_entire_cover_height_constant {M:Type*} (X:M→E3) (f:ℂ→M)
    (onto:Function.Surjective f) (T:E3→L[ℝ]ℝ) (positive:∀ q,0<T (X q))
    (harmonic:∀ z,HarmonicAt (X ∘ f) z):∀ p q,T (X p)=T (X q) := by
  intro p q
  obtain ⟨z,rfl⟩:=onto p
  obtain ⟨w,rfl⟩:=onto q
  exact nonnegative_entire_harmonic_constant (fun a=>(harmonic a).comp_CLM T)
    (fun a=>(positive (f a)).le) z w

end TwoAxisHelicoid.Paper
