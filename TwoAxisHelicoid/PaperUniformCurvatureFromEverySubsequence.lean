import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Absence of a curvature singularity along every reindexing tending to infinity
is exactly the eventual uniform physical bound in some ball. -/
theorem uniform_local_bound_of_no_subsequence_blowup {E M:Type*} [PseudoMetricSpace E]
    (Z:ℕ→M→E)(K:ℕ→M→ℝ)(x:E)
    (exclude:∀f:ℕ→ℕ,Tendsto f atTop atTop→
      ¬(∀V∈𝓝 x,∀B:ℝ,∀ᶠ i:ℕ in atTop,∃q:M,Z (f i) q∈V ∧ B<K (f i) q)):
    ∃δ>0,∃B:ℝ,∀ᶠ i in atTop,∀q:M,dist (Z i q) x<δ→K i q≤B:=by
  by_contra failure
  let e:=fun i:ℕ=>1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  have choose(i:ℕ):∃j≥i,∃q:M,dist (Z j q) x<e i ∧ (i:ℝ)<K j q:=by
    by_contra! no
    apply failure
    refine ⟨e i,ep i,(i:ℝ),eventually_atTop.mpr ⟨i,?_⟩⟩
    intro j hj q hq
    exact no j hj q hq
  choose f grows q loc large using choose
  have inc:Tendsto f atTop atTop:=tendsto_atTop_mono grows tendsto_id
  have nat:Tendsto (fun i:ℕ=>(i:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have tend:Tendsto (fun i:ℕ=>(i:ℝ)+1) atTop atTop:=tendsto_atTop_mono (fun i=>by linarith : ∀i:ℕ,(i:ℝ)≤(i:ℝ)+1) nat
  have zero:Tendsto e atTop (𝓝 0):=by simp only [e,one_div];exact tend.inv_tendsto_atTop
  have dz:Tendsto (fun i=>dist (Z (f i) (q i)) x) atTop (𝓝 0):=squeeze_zero (fun _=>dist_nonneg) (fun i=>(loc i).le) zero
  have pt:Tendsto (fun i=>Z (f i) (q i)) atTop (𝓝 x):=tendsto_iff_dist_tendsto_zero.mpr dz
  apply exclude f inc
  intro V v B
  filter_upwards [pt.eventually v,nat.eventually_ge_atTop B] with i h hh
  exact ⟨q i,h,hh.trans_lt (large i)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_local_bound_of_no_subsequence_blowup
