import TwoAxisHelicoid.PaperEveryIdealAngleSeesGivenFlatCentralPlane
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem each_positive_round_end_circle_has_arbitrarily_large_finite_families_separated_by_a_positive_distance
    {r:ℝ}(rp:0<r)(n:ℕ):∃(u:Fin n→RoundEndIdealCircle r)(δ:ℝ),0<δ ∧
      ∀i j,i≠j→4*δ<dist (u i:ℂ) (u j:ℂ):=by
  let θ:=fun i:Fin n=>((i.val:ℝ)+1)⁻¹
  let u:=fun i:Fin n=>(⟨circleMap 0 r (θ i),by rw [norm_circleMap_zero,abs_of_pos rp]⟩:RoundEndIdealCircle r)
  have ang(i:Fin n):θ i∈Ico 0 (2*Real.pi):=by
    have den:1≤(i.val:ℝ)+1:=by linarith only [Nat.cast_nonneg (α:=ℝ) i.val]
    have b:θ i≤1:=by simpa [θ] using inv_le_one_of_one_le₀ den
    exact ⟨by dsimp [θ];positivity,by linarith only [b,Real.pi_gt_three]⟩
  have inj:Injective (fun i:Fin n=>(u i:ℂ)):=by
    intro i j eq
    have e:=injOn_circleMap_of_abs_sub_le' rp.ne' (by linarith:2*Real.pi-0≤2*Real.pi) (ang i) (ang j) eq
    have k:(i.val:ℝ)+1=(j.val:ℝ)+1:=inv_injective e
    apply Fin.ext
    exact_mod_cast add_right_cancel k
  have positive(i j:Fin n):∀ᶠ δ:ℝ in 𝓝[>] 0,i≠j→4*δ<dist (u i:ℂ) (u j:ℂ):=by
    by_cases eq:i=j
    · exact Eventually.of_forall fun _ h=>(h eq).elim
    have dp:0<dist (u i:ℂ) (u j:ℂ):=dist_pos.mpr (fun h=>eq (inj h))
    have near:∀ᶠ δ:ℝ in 𝓝[>] 0,δ<dist (u i:ℂ) (u j:ℂ)/4:=nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    exact near.mono fun _ h _=>by linarith
  obtain ⟨δ,dp,all⟩:=((show ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
    (Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>positive i j)).exists
  exact ⟨u,δ,dp,all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_positive_round_end_circle_has_arbitrarily_large_finite_families_separated_by_a_positive_distance
