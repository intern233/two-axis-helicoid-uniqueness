import TwoAxisHelicoid.PaperFilledLeafCountability
import TwoAxisHelicoid.CompactChartHarmonic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold
open scoped Topology ContDiff Manifold

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S)

/-- The actual completed minimal leaf is noncompact. All of its spatial
coordinates are harmonic across the adjoined removable points and its
spatial differential is injective there as well. -/
theorem BlowdownRegularAtlas.removableLeaf_noncompact :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ¬ IsCompact (univ : Set (RemovableLeafPoint (A.leaf x) S)) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular xr
  let _ := (A.removableLeaf_connected_countable finer regular xr).1
  intro compact
  let _ := isCompact_univ_iff.mp compact
  let p : RemovableLeafPoint (A.leaf x) S := ⟨x, Or.inl (A.mem_leaf_self x)⟩
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let Y := @RemovableLeafPoint.cartesian (A.leaf x) S
  obtain ⟨smooth, inj⟩ := A.removableLeaf_position_immersion finer regular xr
  have constant (i : Fin 3) (q : RemovableLeafPoint (A.leaf x) S) : Y q i = Y p i := by
    apply compact_connected_chart_harmonic_constant (u := fun w => Y w i)
    · exact (continuous_apply i).comp (surfaceCartesianEquiv.continuous.comp smooth.continuous)
    · intro u
      let e := chartAt ℂ u
      exact ((A.removableLeaf_chart_geometry finer regular xr e (chart_mem_atlas ℂ u)).2 _
        (e.map_source (mem_chart_source ℂ u))).1 i
  have zero : X = fun _ => X p := by
    funext q
    exact congrArg coordinateToEuclidean (funext (fun i => constant i q))
  have inject := inj p
  change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p) at inject
  rw [zero,mfderiv_const] at inject
  have eq : (1 : ℂ) = (0 : ℂ) := inject (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) rfl
  exact one_ne_zero eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_noncompact

