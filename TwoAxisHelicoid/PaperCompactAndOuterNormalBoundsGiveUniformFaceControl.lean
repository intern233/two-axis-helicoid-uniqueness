import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Combine regularity on the finite portion of a plane and a
homogeneous conical estimate at infinity. The resulting slab thickness
is uniform on the entire unbounded plane, outside one prescribed ball. -/
theorem compact_and_outer_cone_flatness_give_global_punctured_slab_flatness
    {S L:Set E3} (closed:IsClosed L) (m:E3) (c:ℝ) (T:E3→ℝ)
    (outer:∀ε:ℝ,0<ε→∃δ>0,∀x∈L\S,|inner ℝ x m|<δ*‖x‖ → T x<ε)
    (localControl:∀x∈L,x≠c • m → inner ℝ x m=c →∀ε:ℝ,0<ε→∃r>0,∀y∈L\S,dist y x<r→T y<ε):
    ∀ε ρ:ℝ,0<ε→0<ρ→∃η>0,∀x∈L\S,ρ≤dist x (c • m)→|inner ℝ x m-c|≤η→T x<ε:=by
  intro ε ρ ep rp
  obtain ⟨δ,dp,cone⟩:=outer ε ep
  by_contra! missed
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have pos(i:ℕ):0<e i:=by dsimp [e];positivity
  choose x xr far near bad using fun i=>missed (e i) (pos i)
  let B:=(|c|+1)/δ
  have bounded(i:ℕ):x i∈closedBall (0:E3) B:=by
    rw [mem_closedBall,dist_zero_right]
    apply (le_div_iff₀ dp).mpr
    have cc:δ*‖x i‖≤|inner ℝ (x i) m|:=le_of_not_gt (fun high=>(bad i).not_gt (cone _ (xr i) high))
    have one:e i≤1:=by dsimp [e];apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) i]
    have sum:=abs_add_le (inner ℝ (x i) m-c) c
    rw [sub_add_cancel] at sum
    linarith [near i]
  obtain ⟨y,_,k,inc,lim⟩:=(isCompact_closedBall (0:E3) B).tendsto_subseq bounded
  have inL:y∈L:=closed.mem_of_tendsto lim (.of_forall fun i=>(xr (k i)).1)
  have out:ρ≤dist y (c • m):=le_of_tendsto_of_tendsto' tendsto_const_nhds (lim.dist tendsto_const_nhds) (fun i=>far (k i))
  have isolated:y≠c • m:=by intro hy;rw [hy,dist_self] at out;linarith
  have nz:Tendsto (fun i=>|inner ℝ (x i) m-c|) atTop (𝓝 0):=squeeze_zero (fun i=>abs_nonneg _) near tendsto_one_div_add_atTop_nhds_zero_nat
  have exactHeight:inner ℝ y m=c:=sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (((lim.inner tendsto_const_nhds).sub_const c).abs) (nz.comp inc.tendsto_atTop)))
  obtain ⟨r,pr,control⟩:=localControl y inL isolated exactHeight ε ep
  obtain ⟨i,good⟩:=(lim.eventually (ball_mem_nhds y pr)).exists
  exact (bad (k i)).not_gt (control _ (xr _) (mem_ball.mp good))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_and_outer_cone_flatness_give_global_punctured_slab_flatness
