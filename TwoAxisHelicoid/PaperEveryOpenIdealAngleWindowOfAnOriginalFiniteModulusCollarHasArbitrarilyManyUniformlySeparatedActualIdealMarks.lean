import TwoAxisHelicoid.PaperOnTheIdealCircleOfEveryNondegenerateOriginalCollarArbitrarilyLargeFiniteFamiliesHaveOneCommonStrictAngularSeparation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem every_positive_round_end_ideal_window_contains_arbitrarily_large_finite_strictly_separated_families
    {r:ℝ}(rp:0<r)(v:RoundEndIdealCircle r){η:ℝ}(ep:0<η)(n:ℕ):
    ∃(u:Fin n→RoundEndIdealCircle r)(δ:ℝ),0<δ ∧ (∀i,dist (u i:ℂ) (v:ℂ)<η) ∧
      ∀i j,i≠j→4*δ<dist (u i:ℂ) (u j:ℂ):=by
  let f:=fun t:ℝ=>(v:ℂ)*circleMap 0 1 t
  have con:Continuous f:=continuous_const.mul (continuous_circleMap _ _)
  have zero:f 0=v:=by simp [f,circleMap]
  obtain ⟨d,dp,near⟩:=Metric.mem_nhds_iff.mp (con.continuousAt.preimage_mem_nhds (show ball (v:ℂ) η∈𝓝 (f 0) from zero ▸ ball_mem_nhds _ ep))
  let a:=min d 1
  have ap:0<a:=lt_min dp zero_lt_one
  let θ:=fun i:Fin n=>a/((i.val:ℝ)+2)
  have sizes(i:Fin n):0<θ i ∧ θ i<a:=by
    have nat:=Nat.cast_nonneg (α:=ℝ) i.val
    exact ⟨div_pos ap (by linarith),div_lt_self ap (by linarith)⟩
  let u:=fun i:Fin n=>(⟨f (θ i),by simp [f,norm_circleMap_zero,v.property]⟩:RoundEndIdealCircle r)
  have nearMarks(i:Fin n):dist (u i:ℂ) (v:ℂ)<η:=near (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos (sizes i).1];exact (sizes i).2.trans_le (min_le_left _ _)))
  have ang(i:Fin n):θ i∈Ico 0 (2*Real.pi):=⟨(sizes i).1.le,((sizes i).2.trans_le (min_le_right _ _)).trans (by linarith [Real.pi_gt_three])⟩
  have vn:(v:ℂ)≠0:=norm_pos_iff.mp (v.property.symm ▸ rp)
  have inj:Injective (fun i:Fin n=>(u i:ℂ)):=by
    intro i j eq
    have e:=injOn_circleMap_of_abs_sub_le' (by norm_num:(1:ℝ)≠0) (by linarith:2*Real.pi-0≤2*Real.pi) (ang i) (ang j) (mul_left_cancel₀ vn eq)
    have den(k:Fin n):(k.val:ℝ)+2≠0:=by positivity
    have eq':(i.val:ℝ)+2=(j.val:ℝ)+2:=by
      have h: a*((j.val:ℝ)+2)=a*((i.val:ℝ)+2):=(div_eq_div_iff (den _) (den _)).mp e
      exact (mul_left_cancel₀ ap.ne' h).symm
    apply Fin.ext
    exact_mod_cast add_right_cancel eq'
  have positive(i j:Fin n):∀ᶠ δ:ℝ in 𝓝[>] 0,i≠j→4*δ<dist (u i:ℂ) (u j:ℂ):=by
    by_cases eq:i=j
    · exact Eventually.of_forall fun _ h=>(h eq).elim
    have dp:0<dist (u i:ℂ) (u j:ℂ):=dist_pos.mpr (fun h=>eq (inj h))
    have near:∀ᶠ δ:ℝ in 𝓝[>] 0,δ<dist (u i:ℂ) (u j:ℂ)/4:=nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    exact near.mono fun _ h _=>by linarith
  obtain ⟨δ,dp,all⟩:=((show ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
    (Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>positive i j)).exists
  exact ⟨u,δ,dp,nearMarks,all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_round_end_ideal_window_contains_arbitrarily_large_finite_strictly_separated_families
