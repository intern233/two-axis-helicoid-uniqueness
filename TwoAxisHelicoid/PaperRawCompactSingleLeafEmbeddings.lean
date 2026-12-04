import TwoAxisHelicoid.PaperSinglePlaqueSupportAngle
import TwoAxisHelicoid.PaperPhysicalNearestFiberNormal
import TwoAxisHelicoid.PaperCompactSingleSheetInjection
import TwoAxisHelicoid.PaperOriginalEndPlanarCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {K:Set E3} (rk:K⊆L\S) (single:∀x∈K,¬HasDoubleNormalSheets s N a l S L x)
    (π:ℕ→E3→s.carrier)
    (nearest:∀j y q,dist y (a j • coordinateToEuclidean (s.position (π j y)))≤dist y (a j • coordinateToEuclidean (s.position q)))
    (conv:TendstoUniformlyOn (fun j z=>a j • coordinateToEuclidean (s.position (π j z))) id (l:Filter ℕ) K)

include finer A regular hits outside nc unit orth rk single nearest conv in
theorem actual_single_sheet_nearest_lifts_injective (ck:IsCompact K):∀ᶠ j in (l:Filter ℕ),InjOn (π j) K:=by
  let X (j:ℕ) (p:s.carrier):=a j • coordinateToEuclidean (s.position p)
  apply compact_lifts_globally_injective ck π (fun _ e=>compact_single_sheet_lifts_have_small_fibers π X conv e)
  intro x k
  let n:=euclideanUnitChartNormal (A.patches x (rk k)).position 0
  obtain ⟨r,rp,ang⟩:=actual_single_plaque_chord_angle finer A (rk k) (regular x (rk k).2) hits N nc unit orth (single x k)
  obtain ⟨δ,dp,nor⟩:=A.all_physical_normals_near_regular_point unit orth finer regular hits outside (rk k) (by norm_num:0<(1/16:ℝ))
  let d:=min r (δ/3)
  have dpos:0<d:=lt_min rp (by linarith)
  refine ⟨d,dpos,?_⟩
  filter_upwards [nor,Metric.tendstoUniformlyOn_iff.mp conv (δ/3) (by linarith)] with j tilt close
  intro u ku v kv eq
  let p:=π j u
  have du:dist u x<d:=ku.2
  have dv:dist v x<d:=kv.2
  have ju:dist u (X j p)<δ/3:=close u ku.1
  have within:dist (X j p) x<δ:=by
    have h:=dist_triangle (X j p) u x;rw [dist_comm (X j p) u] at h
    linarith [min_le_right r (δ/3)]
  have small:coreNormalDistance (N p) n<1/16:=tilt p within
  have ch:|inner ℝ (v-u) n|≤‖v-u‖/4:=ang u ⟨(rk ku.1).1,du.trans_le (min_le_left _ _)⟩ v ⟨(rk kv.1).1,dv.trans_le (min_le_left _ _)⟩
  have mu:∀q,dist u (X j p)≤dist u (X j q):=nearest j u
  have mv:∀q,dist v (X j p)≤dist v (X j q):=by
    intro q;change dist v (X j (π j u))≤dist v (X j q);rw [eq];exact nearest j v q
  obtain ⟨b,bp⟩:=raw_nearest_connector_parallel (A.positive j) (N p) (unit p) (orth p) mu
  obtain ⟨c,cp⟩:=raw_nearest_connector_parallel (A.positive j) (N p) (unit p) (orth p) mv
  have par:∃t:ℝ,v-u=t • N p:=by
    refine ⟨c-b,?_⟩
    change u-X j p=b • N p at bp
    change v-X j p=c • N p at cp
    rw [sub_smul,←cp,←bp];abel
  exact (sub_eq_zero.mp (incompatible_parallel_chord (unit _) small ch par)).symm

include finer A regular hits outside nc unit orth rk single in
theorem actual_compact_single_leaf_in_plane (ck:IsCompact K) (off:(0:E3)∉K) (small:Tendsto a atTop (𝓝 0)):
    ∃f:K→ℝ×ℝ,Topology.IsEmbedding f:=by
  rcases K.eq_empty_or_nonempty with empty|non
  · subst K;exact ⟨fun _=>(0,0),Topology.IsEmbedding.of_subsingleton _⟩
  obtain ⟨U,π,_,ki,ct,near,cv⟩:=raw_single_sheet_compact_sets_have_continuous_uniform_lifts finer A ck non rk
    (fun x k=>regular x (rk k).2) (fun x k=>hits x (rk k).1) N nc unit orth single
  have inj:=actual_single_sheet_nearest_lifts_injective finer A regular hits outside N nc unit orth rk single π near cv ck
  have plane:=compact_lifts_to_plane (s:=s) (small.mono_left finer) ck off ki π ct cv
  obtain ⟨j,ij,⟨f,ff⟩⟩:=(inj.and plane).exists
  let _ : CompactSpace K :=isCompact_iff_compactSpace.mp ck
  exact ⟨f,(f.continuous.isClosedEmbedding (fun x y e=>Subtype.ext (ij x.2 y.2 ((ff x y).mp e)))).isEmbedding⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_single_sheet_nearest_lifts_injective
#print axioms TwoAxisHelicoid.Paper.actual_compact_single_leaf_in_plane
