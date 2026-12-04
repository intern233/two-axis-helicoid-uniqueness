import TwoAxisHelicoid.PaperFilledPlaneSectionSpatialEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology Bornology
open scoped Topology ContDiff RealInnerProductSpace

/-- When the other sheets occupy parallel planes and the singular set
lies in the zero plane, each component of each nonzero cut of a true
one-sheet leaf physically reaches every larger concentric sphere. -/
theorem BlowdownRegularAtlas.single_filled_slice_reaches_every_exterior_sphere_between_double_planes
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y∈L, ∀ V∈𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y∉L, ∃ V∈𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x∈L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖=1)
    (orth : ∀ q w, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) w)) (N q)=0)
    (single : ∀ y∈A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) (shrinks : Tendsto a atTop (𝓝 0))
    (n : E3) (singularZero : ∀ y∈S, inner ℝ y n = 0)
    (doublePlanes : ∀ y, HasDoubleNormalSheets s N a l S L y →
      A.leaf y = {w : E3 | inner ℝ w n = inner ℝ y n} \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ p : RemovableLeafPoint (A.leaf x) S, inner ℝ p.position n ≠ 0 →
      let K := connectedComponentIn {q : RemovableLeafPoint (A.leaf x) S | inner ℝ q.position n = inner ℝ p.position n} p
      ∀ R : ℝ, ‖p.position‖ ≤ R → ∃ q∈K, ‖RemovableLeafPoint.position q‖ = R := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular xr
  intro p non K R le
  let m := surfaceCartesianEquiv n
  let X := @RemovableLeafPoint.position (A.leaf x) S
  have coord (e : E3) : m ⬝ᵥ surfaceCartesianEquiv e = inner ℝ e n := by
    rw [←disk_cartesian_inner]
    exact real_inner_comm e n
  have eqS : {q : RemovableLeafPoint (A.leaf x) S | m ⬝ᵥ q.cartesian = m ⬝ᵥ p.cartesian} =
      {q | inner ℝ q.position n = inner ℝ p.position n} := by
    ext q
    change (m ⬝ᵥ surfaceCartesianEquiv q.position = m ⬝ᵥ surfaceCartesianEquiv p.position) ↔ _
    rw [coord,coord]
    rfl
  have ub : ¬ IsBounded (X '' K) := by
    have alt := A.single_filled_plane_component_spatial_escape finer regular hits outside xr N nc unit orth single shrinks m p
    dsimp only at alt
    rw [eqS] at alt
    rcases alt with ok|⟨y,_,height,missing⟩
    · exact ok
    change m ⬝ᵥ surfaceCartesianEquiv y = m ⬝ᵥ surfaceCartesianEquiv p.position at height
    rw [coord,coord] at height
    rcases missing with ys|⟨_,off,doub⟩
    · exact (non (height.symm.trans (singularZero y ys))).elim
    have pS : p.position∉S := fun ps => non (singularZero _ ps)
    have pleaf : p.position∈A.leaf x := p.lies.resolve_right (fun h => pS h.1)
    have ply : p.position∈A.leaf y := (doublePlanes y doub).symm ▸ ⟨height.symm,pS⟩
    rcases A.leaf_eq_or_disjoint x y with eq|dis
    · exact (off (eq.symm ▸ A.mem_leaf_self y)).elim
    · exact (disjoint_left.mp dis pleaf ply).elim
  obtain ⟨q,qk,large⟩ : ∃ q∈K, R < ‖X q‖ := by
    by_contra! h
    exact ub (isBounded_iff_forall_norm_le.mpr ⟨R,by rintro _ ⟨q,hq,rfl⟩; exact h q hq⟩)
  have pc : IsPreconnected K := isPreconnected_connectedComponentIn
  have here : p∈K := mem_connectedComponentIn (show inner ℝ p.position n=inner ℝ p.position n from rfl)
  have cont : Continuous X := (A.removableLeaf_position_immersion finer regular xr).1.continuous
  exact pc.intermediate_value here qk cont.norm.continuousOn ⟨le,large.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_filled_slice_reaches_every_exterior_sphere_between_double_planes
