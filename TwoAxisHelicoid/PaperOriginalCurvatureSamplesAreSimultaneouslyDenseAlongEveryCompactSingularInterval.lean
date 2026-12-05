import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Pointwise singularity on a compact set gives a simultaneous original
curvature-density estimate at *every* point of the set and on each
sufficiently late original surface. -/
theorem high_original_curvature_samples_eventually_cover_every_compact_singular_set
    {ι M:Type*}{l:Filter ι}(X:ι→M→E3)(κ:ι→M→ℝ){K:Set E3}(compact:IsCompact K)
    (sing:∀x∈K,∀V∈𝓝 x,∀A:ℝ,∀ᶠ i in l,∃p:M,X i p∈V ∧ A<κ i p)
    {ε:ℝ}(ep:0<ε)(A:ℝ):
    ∀ᶠ i in l,∀x∈K,∃p:M,dist (X i p) x<ε ∧ A<κ i p:=by
  obtain ⟨F,fk,finite,cover⟩:=compact.finite_cover_balls (half_pos ep)
  have picks:∀x∈F,∀ᶠ i in l,∃p:M,X i p∈ball x (ε/2) ∧ A<κ i p:=fun x xf=>sing x (fk xf) _ (ball_mem_nhds _ (half_pos ep)) A
  filter_upwards [(eventually_all_finite finite).mpr picks] with i all x xk
  obtain ⟨y,hy⟩:=mem_iUnion.mp (cover xk)
  obtain ⟨yf,near⟩:=mem_iUnion.mp hy
  obtain ⟨p,there,high⟩:=all y yf
  refine ⟨p,?_,high⟩
  linarith only [dist_triangle (X i p) y x,mem_ball.mp there,mem_ball.mp near,dist_comm x y]

/-- A strictly increasing choice of original indices preserves each
individual eventual row, even when the rows depend on an ultrafilter. -/
theorem strict_original_diagonal_for_countably_many_scale_windows
    {l:Filter ℕ}[NeBot l](finer:l≤atTop)(P:ℕ→ℕ→Prop)(rows:∀n,∀ᶠ i in l,P n i):
    ∃j:ℕ→ℕ,StrictMono j ∧ ∀n,P n (j n):=by
  have pick(n b:ℕ):∃i:ℕ,b ≤ i ∧ P n i:=(Filter.Eventually.and (finer (eventually_ge_atTop b)) (rows n)).exists
  choose f grow good using pick
  let j:ℕ→ℕ:=Nat.rec (f 0 0) (fun n z=>f (n+1) (z+1))
  refine ⟨j,strictMono_nat_of_lt_succ (fun n=>by change j n<f (n+1) (j n+1);exact grow _ _),?_⟩
  intro n
  cases n with
  | zero=>exact good 0 0
  | succ n=>exact good (n+1) (j n+1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.high_original_curvature_samples_eventually_cover_every_compact_singular_set
#print axioms TwoAxisHelicoid.Paper.strict_original_diagonal_for_countably_many_scale_windows

