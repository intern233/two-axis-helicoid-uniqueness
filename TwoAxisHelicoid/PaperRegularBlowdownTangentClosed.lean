import TwoAxisHelicoid.PaperSameSpatialLimitNormalKernels
import TwoAxisHelicoid.PaperRawIsolatedPlaneBlowdownImpossible
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A vector which is tangent to the blowdown along a converging sequence
of regular points is tangent at its regular limit. The points may come
from different leaves. A single original scale is chosen for each pair
of approximating centers. -/
theorem raw_regular_blowdown_tangent_graph_sequentially_closed {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S) (bound:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (y:ℕ→E3) (inside:∀ k,y k∈L \ S) (converges:Tendsto y atTop (𝓝 x))
    (v:ℕ→Fin 3→ℝ) (w:Fin 3→ℝ) (vw:Tendsto v atTop (𝓝 w)) (tangent:∀ k,v k∈A.tangentPlane (y k)) : w∈A.tangentPlane x := by
  classical
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨q,c,uc,cq,nq,kc⟩:=actual_blowdown_regular_normal_witness A reg normal
  choose p b ub cp np kb using fun k=>actual_blowdown_regular_normal_witness A (inside k) normal
  let X (j:ℕ) (t:s.carrier):= a j • coordinateToEuclidean (s.position t)
  let n (t:s.carrier):=N (coordinateToEuclidean (s.position t))
  let e (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have ep (k:ℕ): 0<e k := by dsimp [e];positivity
  have el:Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ex (k:ℕ) : ∃ j:ℕ,k≤j ∧ dist (X j (p k j)) (y k)<e k ∧ dist (n (p k j)) (b k)<e k ∧
      dist (X j (q j)) x<e k ∧ dist (n (q j)) c<e k := by
    have geEventually:∀ᶠ j in (l:Filter ℕ), k≤j:=finer (eventually_ge_atTop k)
    exact (geEventually.and ((Metric.tendsto_nhds.mp (cp k) _ (ep k)).and
      ((Metric.tendsto_nhds.mp (np k) _ (ep k)).and ((Metric.tendsto_nhds.mp cq _ (ep k)).and
      (Metric.tendsto_nhds.mp nq _ (ep k)))))).exists
  choose j ge xp nb xq nc using ex
  have jl:Tendsto j atTop atTop := tendsto_atTop_mono ge tendsto_id
  let k:Ultrafilter ℕ:=Ultrafilter.of atTop
  have finerK:(k:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨b',ub',bl⟩:=norm_one_field_ultrafilter_limit k b ub
  have small (f g:ℕ→E3) (h:∀ i,dist (g i) (f i)<e i) :
      Tendsto (fun i=>dist (f i) (g i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i=>dist_nonneg) _ el
    intro i;rw [dist_comm];exact (h i).le
  have pl:Tendsto (fun i=>X (j i) (p i (j i))) atTop (𝓝 x):=converges.congr_dist (small _ _ xp)
  have ql:Tendsto (fun i=>X (j i) (q (j i))) atTop (𝓝 x):=tendsto_const_nhds.congr_dist (small _ _ xq)
  have npl:Tendsto (fun i=>n (p i (j i))) (k:Filter ℕ) (𝓝 b'):=bl.congr_dist ((small _ _ nb).mono_left finerK)
  have nql:Tendsto (fun i=>n (q (j i))) (k:Filter ℕ) (𝓝 c):=tendsto_const_nhds.congr_dist ((small _ _ nc).mono_left finerK)
  obtain ⟨V,near,B,bd⟩:=bound
  have agree:=raw_same_spatial_center_normal_kernels normal (a ∘ j) (fun i=>A.positive _) finerK
    (fun i=>p i (j i)) (fun i=>q (j i)) pl ql ⟨V,near,B,jl.eventually bd⟩ ub' uc npl nql w
  have perp : ⟪coordinateToEuclidean w,b'⟫_ℝ=0 := by
    have vv:Tendsto (fun i=>coordinateToEuclidean (v i)) (k:Filter ℕ) (𝓝 (coordinateToEuclidean w)):=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (vw.mono_left finerK)
    apply tendsto_nhds_unique (vv.inner bl)
    exact tendsto_const_nhds.congr' (.of_forall fun i=>((kb i (v i)).mp (tangent i)).symm)
  exact (kc w).mpr (agree.mp perp)

theorem raw_regular_blowdown_tangent_closed_under_limits {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S) (bound:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (y:ℕ→E3) (inside:∀ k,y k∈L \ S) (converges:Tendsto y atTop (𝓝 x))
    (w:Fin 3→ℝ) (tangent:∀ k,w∈A.tangentPlane (y k)) : w∈A.tangentPlane x :=
  raw_regular_blowdown_tangent_graph_sequentially_closed finer A reg bound y inside converges (fun _=>w) w tendsto_const_nhds tangent
end
end TwoAxisHelicoid.Paper
