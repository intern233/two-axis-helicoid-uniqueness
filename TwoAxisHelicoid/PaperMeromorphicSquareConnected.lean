import TwoAxisHelicoid.PaperMeromorphicSquareIsomorphismLocal
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The global connected-domain part of the meromorphic-square argument.
A single nonzero meromorphic germ forces nonzero germs everywhere; after
removing zeros and poles the ratio is one constant sign. No global
nowhere-zero hypothesis or branch choice is supplied as an input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
set_option maxHeartbeats 1600000

theorem meromorphic_same_square_connected_sign {U : Set ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hfn : ∃ z∈U,meromorphicOrderAt f z≠⊤)
    (hsq : ∀ z∈U,(fun w => f w^2)=ᶠ[𝓝[≠] z] fun w => g w^2) :
    ∃ ε : ℂ,ε^2=1 ∧ ∀ z∈U,(fun w => ε*f w)=ᶠ[𝓝[≠] z] g := by
  let r : ℂ → ℂ := fun w => g w/f w
  let a := toMeromorphicNFOn r U
  have hr : MeromorphicOn r U := fun z hz => (hg z hz).div (hf z hz)
  obtain ⟨z0,hz0,hfinite⟩ := hfn
  have hfiniteAll : ∀ z∈U,meromorphicOrderAt f z≠⊤ :=
    fun z hz => hf.meromorphicOrderAt_ne_top_of_isPreconnected hc hz0 hz hfinite
  have he (z : ℂ) (hz : z∈U) : a=ᶠ[𝓝[≠] z] r :=
    hr.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have han (z : ℂ) (hz : z∈U) : AnalyticAt ℂ a z := by
    apply meromorphicNF_square_analytic (g:=fun _ => (1:ℂ))
      (show MeromorphicNFAt a z from meromorphicNFOn_toMeromorphicNFOn r U hz) analyticAt_const
    filter_upwards [he z hz,hsq z hz,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf z hz)).mp (hfiniteAll z hz)] with w hew hsw hfw
    rw [hew]
    dsimp only [r]
    rw [div_pow,← hsw,div_self (pow_ne_zero 2 hfw)]
  have hasq (z : ℂ) (hz : z∈U) : a z^2=1 := by
    have hnear : (fun w => a w^2)=ᶠ[𝓝[≠] z] fun _ => (1:ℂ) := by
      filter_upwards [he z hz,hsq z hz,
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf z hz)).mp (hfiniteAll z hz)] with w hew hsw hfw
      rw [hew]
      dsimp only [r]
      rw [div_pow,← hsw,div_self (pow_ne_zero 2 hfw)]
    exact ((((han z hz).pow 2).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp hnear).self_of_nhds
  have hmaps : MapsTo a U ({1,-1}:Set ℂ) := by
    intro z hz
    have hp : (a z-1)*(a z+1)=0 := by linear_combination hasq z hz
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by change a z= -1;linear_combination h)
  have hconst (z : ℂ) (hz : z∈U) : a z=a z0 :=
    hc.constant_of_mapsTo ((finite_singleton (-1:ℂ)).insert 1).isDiscrete
      (fun w hw => (han w hw).continuousAt.continuousWithinAt) hmaps hz hz0
  refine ⟨a z0,hasq z0 hz0,?_⟩
  intro z hz
  filter_upwards [he z hz,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf z hz)).mp (hfiniteAll z hz),
    (show ∀ᶠ w in 𝓝 z,w∈U from hU.mem_nhds hz).filter_mono nhdsWithin_le_nhds] with w hew hfw hwU
  rw [← hconst w hwU,hew]
  exact div_mul_cancel₀ (g w) hfw

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_same_square_connected_sign
