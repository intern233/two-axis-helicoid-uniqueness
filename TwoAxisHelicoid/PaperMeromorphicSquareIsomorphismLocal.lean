import TwoAxisHelicoid.PaperMeromorphicSquareParity

/-! The local removable-isomorphism argument in Lemma 8.3(4), valid in
an arbitrary Riemann-surface chart and arbitrary nonzero holomorphic frames.
Poles and zeros of the two meromorphic sections are allowed. Their ratio
extends as a nonvanishing holomorphic coefficient; invertibility is derived
from the actual equality of the two quadratic differentials. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff
set_option maxHeartbeats 1800000

/-- If f and g are meromorphic section coefficients, and p,q are the
nonzero holomorphic square coefficients of the two local frames, then
f²p=g²q gives the unique holomorphic, nowhere-zero local isomorphism
coefficient a with af=g and a²q=p, including the center of a pole or zero. -/
theorem meromorphic_same_square_local_isomorphism
    {f g p q : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z)
    (hp : AnalyticAt ℂ p z) (hq : AnalyticAt ℂ q z)
    (hpn : p z≠0) (hqn : q z≠0)
    (hfn : meromorphicOrderAt f z≠⊤)
    (hsq : (fun w => f w^2*p w)=ᶠ[𝓝[≠] z] fun w => g w^2*q w) :
    ∃ a : ℂ → ℂ,AnalyticAt ℂ a z ∧ a z≠0 ∧
      (fun w => a w^2*q w)=ᶠ[𝓝 z] p ∧
      (fun w => a w*f w)=ᶠ[𝓝[≠] z] g ∧
      ∀ b : ℂ → ℂ,AnalyticAt ℂ b z →
        (fun w => b w*f w)=ᶠ[𝓝[≠] z] g → b=ᶠ[𝓝 z] a := by
  let r : ℂ → ℂ := fun w => g w/f w
  let a : ℂ → ℂ := toMeromorphicNFAt r z
  have hr : MeromorphicAt r z := hg.div hf
  have haNF : MeromorphicNFAt a z := meromorphicNFAt_toMeromorphicNFAt
  have he : a=ᶠ[𝓝[≠] z] r := hr.eq_nhdsNE_toMeromorphicNFAt.symm
  have hfn' : ∀ᶠ w in 𝓝[≠] z,f w≠0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp hfn
  have hqn' : ∀ᶠ w in 𝓝[≠] z,q w≠0 :=
    (hq.continuousAt.eventually_ne hqn).filter_mono nhdsWithin_le_nhds
  have hasq : (fun w => a w^2)=ᶠ[𝓝[≠] z] fun w => p w/q w := by
    filter_upwards [he,hfn',hqn',hsq] with w hew hfw hqw hsw
    rw [hew]
    dsimp only [r]
    field_simp [hfw,hqw]
    linear_combination -hsw
  have ha : AnalyticAt ℂ a z := meromorphicNF_square_analytic haNF (hp.div hq hqn) hasq
  have hsquare : (fun w => a w^2*q w)=ᶠ[𝓝 z] p := by
    apply (((ha.pow 2).mul hq).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hp.continuousAt).mp
    filter_upwards [hasq,hqn'] with w hw hqw
    exact (eq_div_iff hqw).mp hw
  have han : a z≠0 := by
    intro hz
    have h := hsquare.self_of_nhds
    change a z^2*q z=p z at h
    rw [hz,zero_pow (by decide),zero_mul] at h
    exact hpn h.symm
  have haf : (fun w => a w*f w)=ᶠ[𝓝[≠] z] g := by
    filter_upwards [he,hfn'] with w hew hfw
    rw [hew]
    exact div_mul_cancel₀ (g w) hfw
  refine ⟨a,ha,han,hsquare,haf,?_⟩
  intro b hb hbf
  apply (hb.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ha.continuousAt).mp
  filter_upwards [haf,hbf,hfn'] with w haw hbw hfw
  exact mul_right_cancel₀ hfw (hbw.trans haw.symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_same_square_local_isomorphism
