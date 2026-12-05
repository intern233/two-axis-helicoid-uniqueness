import TwoAxisHelicoid.PaperRawAllDoubleLeavesPlanar
import TwoAxisHelicoid.PaperImmersedPlaneProjectionChart
import TwoAxisHelicoid.PaperIntrinsicWholeProjectionDisks
import TwoAxisHelicoid.PaperAffinePlaneMissingOriginCoverage
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal Matrix
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every genuine double leaf fills an affine plane at all nonzero points
after its actual removable singularities are filled. No restrictions are
placed on the other singular points or the other leaves of the raw blowdown. -/
theorem raw_every_double_leaf_fills_its_affine_plane_at_regular_or_nonzero_points
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  ∀ (x:E3) (_reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
    HasDoubleNormalSheets s N a l S L p.position →
    ∃ n : E3, ‖n‖ = 1 ∧
      (∀ q : RemovableLeafPoint (A.leaf x) S, inner ℝ n q.position = inner ℝ n x) ∧
      ∀ y : E3, (y ≠ 0 ∨ y ∉ S) → inner ℝ n y = inner ℝ n x →
        ∃ q : RemovableLeafPoint (A.leaf x) S, q.position = y := by
  intro x reg p dbl
  obtain ⟨m,d,unit,flat⟩ := raw_every_physical_double_leaf_lies_in_one_affine_plane
    hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x reg p dbl
  let n := coordinateToEuclidean m
  have dot (y:E3) : inner ℝ n y = m ⬝ᵥ WithLp.ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    rfl
  have ns : ‖n‖^2=1 := by rw [←real_inner_self_eq_norm_sq,dot]; exact unit
  have un : ‖n‖=1 := by nlinarith [norm_nonneg n]
  let _ := (A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _ := (A.removableLeafChartCore finer regular reg).toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular reg
  let _ := A.removableLeaf_hausdorff finer regular reg
  let _ := (A.removableLeaf_connected_countable finer regular reg).2.1
  let _ := (A.removableLeaf_connected_countable finer regular reg).1
  let g := A.removableLeafInducedMetric finer regular reg
  let _ := intrinsicSurfaceMetric g
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let F := concentrationPlaneProjection un ∘ X
  let _ : Nonempty (RemovableLeafPoint (A.leaf x) S) := ⟨p.toRemovable⟩
  have hxd : inner ℝ n x = d := (dot x).trans (flat x (A.mem_leaf_self x))
  have closed : IsClosed {y : E3 | inner ℝ n y = d} := isClosed_eq (innerSL ℝ n).continuous continuous_const
  have fill (q : RemovableLeafPoint (A.leaf x) S) : inner ℝ n (X q) = inner ℝ n x :=
    (show inner ℝ n (X q) = d from closure_minimal
      (fun y hy => (dot y).trans (flat y hy)) closed (A.filled_leaf_position_mem_regular_closure q)).trans hxd.symm
  obtain ⟨sm,imm⟩ := A.removableLeaf_position_immersion finer regular reg
  have bounds := immersed_affine_plane_projection_is_local_diffeomorphism X sm imm un _ fill
  have localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F := fun q => (bounds q).1
  have normg (q : RemovableLeafPoint (A.leaf x) S) (v : TangentSpace 𝓘(ℝ,ℂ) q) :
      Real.sqrt (g.inner q v v) = ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖ := by
    have eq : g.inner q v v = ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖^2 := by rw [← real_inner_self_eq_norm_sq];rfl
    rw [eq,Real.sqrt_sq (norm_nonneg _)]
  have only := (raw_filled_double_missing_only_origin_and_global_curvature_bound
    hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x reg p dbl).1
  have lip := intrinsic_lipschitz_on_whole_projection_disks g F 2 (fun q => ⟨localF q, fun v => by
    rw [normg]; exact (bounds q).2 v⟩)
  refine ⟨n,un,fill,?_⟩
  intro y cond hy
  by_cases nz : y ≠ 0
  · exact plane_image_contains_every_nonzero_point_of_only_missing_origin
      (K:=2) X un _ fill only localF.isLocalHomeomorph lip y nz hy
  have zero : y = 0 := not_ne_iff.mp nz
  have regularZero : (0:E3) ∉ S := zero ▸ cond.resolve_left nz
  have allcon (u : ℕ → RemovableLeafPoint (A.leaf x) S) (cu : CauchySeq u) :
      ∃ q, Tendsto u atTop (𝓝 q) := by
    by_contra miss
    obtain ⟨o,_,cv,alt⟩ := A.filled_leaf_cauchy_alternative finer regular reg hits outside u cu
    have eq := tendsto_nhds_unique cv (only u cu miss)
    exact regularZero (eq ▸ alt.resolve_right miss)
  let z := concentrationPlaneProjection un y
  have off : z ∈ ({z+1}ᶜ : Set ℂ) := by simp
  obtain ⟨q,hq⟩ := flat_projection_range_contains_punctured_plane localF.isLocalHomeomorph lip
    (z+1) (fun u cu miss => (miss (allcon u cu)).elim) off
  exact ⟨q,plane_projection_and_height_separate_points un hq
    ((real_inner_comm _ _).trans ((fill q).trans (hy.symm.trans (real_inner_comm _ _))))⟩

/-- Every genuine double leaf fills an affine plane at all nonzero points
after its actual removable singularities are filled. No restrictions are
placed on the other singular points or the other leaves of the raw blowdown. -/
theorem raw_every_double_leaf_fills_its_affine_plane_off_origin
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  ∀ (x:E3) (_reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
    HasDoubleNormalSheets s N a l S L p.position →
    ∃ n : E3, ‖n‖ = 1 ∧
      (∀ q : RemovableLeafPoint (A.leaf x) S, inner ℝ n q.position = inner ℝ n x) ∧
      ∀ y : E3, y ≠ 0 → inner ℝ n y = inner ℝ n x →
        ∃ q : RemovableLeafPoint (A.leaf x) S, q.position = y := by
  intro x reg p dbl
  obtain ⟨n,unit,flat,cover⟩ := raw_every_double_leaf_fills_its_affine_plane_at_regular_or_nonzero_points
    hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x reg p dbl
  exact ⟨n,unit,flat,fun y nz => cover y (Or.inl nz)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_every_double_leaf_fills_its_affine_plane_at_regular_or_nonzero_points
#print axioms TwoAxisHelicoid.Paper.raw_every_double_leaf_fills_its_affine_plane_off_origin
