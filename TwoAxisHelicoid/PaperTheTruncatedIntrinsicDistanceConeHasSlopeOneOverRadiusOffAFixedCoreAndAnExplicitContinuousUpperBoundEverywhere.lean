import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped NNReal Topology

/-- The scalar cone with an inner cutoff is globally one-Lipschitz. Once its
argument leaves the fixed inner transition, its exact Lipschitz constant bound
is the reciprocal of the outer radius. -/
theorem the_truncated_distance_cone_admits_a_continuous_local_lipschitz_bound_constant_outside_its_inner_band
    {A R h:ℝ} (ap:1≤A) (large:A+5≤R) (hp:0<h) :
    let F := fun t:ℝ=>min (max 0 (t-A)) (max 0 (1-(t+h)/R))
    let B := fun t:ℝ=>1/R+min 1 (max 0 (A+3-t))
    Continuous F ∧ Continuous B ∧ (∀t:ℝ,0≤B t ∧ B t≤2) ∧
      (∀t≥0,F t∈Icc 0 1) ∧
      (∀t:ℝ,F t≠0→A<t ∧ t<R-h) ∧ (∀t:ℝ,A+3<t→B t=1/R) ∧
      ∀x:ℝ,∃b>0,LipschitzOnWith (Real.toNNReal (B x)) F (ball x b) := by
  intro F B
  have rp:0<R:=by linarith
  have ri:0<1/R:=one_div_pos.mpr rp
  have r1:1/R≤1:=by rw [div_le_iff₀ rp];linarith
  let G := fun t:ℝ=>max 0 (1-(t+h)/R)
  have shifted : LipschitzWith 1 (fun t:ℝ=>t-A) := by
    refine LipschitzWith.of_dist_le_mul fun t u=>?_
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rw [show t-A-(u-A)=t-u by ring]
  have scaled : LipschitzWith (Real.toNNReal (1/R)) (fun t:ℝ=>1-(t+h)/R) := by
    refine LipschitzWith.of_dist_le_mul fun t u=>?_
    rw [Real.coe_toNNReal _ ri.le,Real.dist_eq,Real.dist_eq]
    rw [show 1-(t+h)/R-(1-(u+h)/R)=(u-t)/R by ring,abs_div,abs_of_pos rp,abs_sub_comm u t]
    exact le_of_eq (by ring)
  have gLip : LipschitzWith (Real.toNNReal (1/R)) G := scaled.const_max 0
  have invle : Real.toNNReal (1/R) ≤ 1 := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono r1
  have global : LipschitzWith 1 F := by
    simpa only [max_self] using (shifted.const_max 0).min (gLip.weaken invle)
  have onFar (t:ℝ) (far:A+1<t) : F t=G t := by
    have nneg : 0 ≤ (t+h)/R := div_nonneg (by linarith) rp.le
    dsimp [F,G]
    rw [min_eq_right (by
      apply (max_le (by positivity) ?_)
      exact (by linarith [le_max_right (0:ℝ) (t-A)]))]
  refine ⟨global.continuous,by dsimp [B];fun_prop,?_,?_,?_,?_,?_⟩
  · intro t
    exact ⟨add_nonneg ri.le (le_min zero_le_one (le_max_left _ _)),by dsimp [B];linarith only [r1,min_le_left (1:ℝ) (max 0 (A+3-t))]⟩
  · intro t nt
    exact ⟨le_min (le_max_left _ _) (le_max_left _ _),
      (min_le_right _ _).trans (max_le zero_le_one (by linarith [div_nonneg (add_nonneg nt hp.le) rp.le]))⟩
  · intro t ne
    have pos : 0<F t := lt_of_le_of_ne (le_min (le_max_left _ _) (le_max_left _ _)) ne.symm
    obtain ⟨inr,out⟩ := lt_min_iff.mp pos
    have inside := (lt_max_iff.mp inr).resolve_left (lt_irrefl _)
    have outside := (lt_max_iff.mp out).resolve_left (lt_irrefl _)
    have near : (t+h)/R<1 := by linarith
    have st := (div_lt_iff₀ rp).mp near
    exact ⟨by linarith,by linarith⟩
  · intro t high
    dsimp [B]
    rw [max_eq_left (by linarith),min_eq_right zero_le_one,add_zero]
  · intro x
    by_cases small : x≤A+2
    · have atx : 1≤B x := by dsimp [B];rw [min_eq_left (by linarith [le_max_right (0:ℝ) (A+3-x)])];linarith
      refine ⟨1,zero_lt_one,global.lipschitzOnWith.weaken ?_⟩
      simpa only [Real.toNNReal_one] using Real.toNNReal_mono atx
    · have xx : A+1<x := by linarith
      refine ⟨x-(A+1),sub_pos.mpr xx,?_⟩
      have near (t:ℝ) (ht:t∈ball x (x-(A+1))) : A+1<t := by
        have hdist:=abs_lt.mp (show |t-x|<x-(A+1) from mem_ball.mp ht)
        linarith [hdist.1]
      apply LipschitzOnWith.of_dist_le_mul
      intro t ht u hu
      rw [onFar _ (near _ ht),onFar _ (near _ hu)]
      apply (gLip.dist_le_mul t u).trans
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      exact_mod_cast Real.toNNReal_mono (show 1/R≤B x from le_add_of_nonneg_right (le_min zero_le_one (le_max_left _ _)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_truncated_distance_cone_admits_a_continuous_local_lipschitz_bound_constant_outside_its_inner_band
