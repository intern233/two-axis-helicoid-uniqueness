import TwoAxisHelicoid.PaperFilledLeafTrueSpatialNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Topology

theorem BlowdownRegularAtlas.filled_leaf_parameter_tangents_are_orthogonal
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) (N : RemovableLeafPoint (A.leaf x) S → E3)
    (orth : ∀ (P : RemovableLeafChart (A.leaf x) S) c, c ∈ P.domain → ∀ v : ℂ,
      inner ℝ (coordinateToEuclidean (fderiv ℝ P.X c v)) (N (P.point c)) = 0) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : E → RemovableLeafPoint (A.leaf x) S)
      t (D : E →L[ℝ] RawSpatialCoordinates), ContinuousAt γ t → HasFDerivAt (RemovableLeafPoint.cartesian ∘ γ) D t →
        ∀ v : E, inner ℝ (coordinateToEuclidean (D v)) (N (γ t)) = 0 := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro E _ _ γ t D cg dz
  let W := RemovableLeafPoint (A.leaf x) S
  let X := @RemovableLeafPoint.cartesian (A.leaf x) S
  let Z := X ∘ γ
  obtain ⟨P,hp⟩ := A.removableLeaf_has_chart xr (γ t)
  let c := P.center
  have cd : c ∈ P.domain := P.center_mem
  have cp : P.point c = γ t := RemovableLeafPoint.ext ((P.point_position cd).trans hp)
  let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv ∈ C.atlas from ⟨P,rfl⟩)
  have cm : c ∈ e.target := cd
  have base : Z t = P.X c := (congrArg surfaceCartesianEquiv hp).symm
  have onDisk (w : ℂ) (wd : w ∈ P.domain) : X (P.point w) = P.X w :=
    congrArg surfaceCartesianEquiv (P.point_position wd)
  obtain ⟨B,factor⟩ := actual_immersed_parameter_tangent_factors (Z := P.X) (P.analyticAt cd).contDiffAt
    (P.regular c cd).2.2 dz base (fun T tn => by
      have et : e (γ t) = c := (congrArg e cp.symm).trans (e.right_inv cm)
      have orig : γ t ∈ e.source := cp ▸ e.map_target cm
      have near : ∀ᶠ w in 𝓝 t, e (γ w) ∈ T := ((e.continuousAt orig).tendsto.comp cg.tendsto) (et.symm ▸ tn)
      filter_upwards [near,cg.eventually (e.open_source.mem_nhds orig)] with w wt ws
      refine ⟨e (γ w),wt,?_⟩
      have eq : P.point (e (γ w)) = γ w := e.left_inv ws
      exact (onDisk _ (e.map_source ws)).symm.trans (congrArg X eq))
  intro v
  rw [factor,ContinuousLinearMap.comp_apply,←cp]
  exact orth P c cd (B v)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_parameter_tangents_are_orthogonal
