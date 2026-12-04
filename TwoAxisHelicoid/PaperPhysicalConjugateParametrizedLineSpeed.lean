import TwoAxisHelicoid.PaperPhysicalSmoothPositionInHeightCoordinates
import TwoAxisHelicoid.PaperPhysicalHeightLineSpeedIdentity
import TwoAxisHelicoid.PaperFilledLeafAllParameterTangents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- The actual speed in the conjugate height parametrization is the
reciprocal of the magnitude of the spatial cross product N × m.
Smoothness of the spatial curve follows from the inverse chart. -/
theorem BlowdownRegularAtlas.true_velocity_in_conjugate_height_on_an_actual_slice
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates,
      let heights := fun q => (m ⬝ᵥ RemovableLeafPoint.cartesian q,m ⬝ᵥ h.primitive q)
      ∀ (γ : ℝ → RemovableLeafPoint (A.leaf x) S) (t c : ℝ), ContinuousAt γ t →
        IsLocalHomeomorphOn heights {γ t} → (∀ᶠ b in 𝓝 t, heights (γ b) = (c,b)) →
          let Z := RemovableLeafPoint.position ∘ γ
          ContDiffAt ℝ ∞ Z t ∧ ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (γ t)) ⨯₃ m)‖ * ‖deriv Z t‖ = 1 := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m heights γ t c cg coord param Z
  let X := @RemovableLeafPoint.cartesian (A.leaf x) S
  let H := physicalHeightCovector m
  let Y := X ∘ γ
  obtain ⟨J,sm,eq⟩ := A.filled_leaf_spatial_position_in_two_height_coordinates finer regular xr h m _ coord
  have pairBase : heights (γ t) = (c,t) := param.self_of_nhds
  have germ : Y =ᶠ[𝓝 t] fun b => J (c,b) := by
    filter_upwards [cg.eventually eq,param] with b hb arg
    exact hb.trans (congrArg J arg)
  have smY : ContDiffAt ℝ ∞ Y t := by
    apply ContDiffAt.congr_of_eventuallyEq _ germ
    change ContDiffAt ℝ ∞ J (heights (γ t)) at sm
    exact (pairBase ▸ sm).comp (f := fun b : ℝ => (c,b)) t (contDiffAt_const.prodMk contDiffAt_id)
  have sZ : ContDiffAt ℝ ∞ Z t := coordinateToEuclidean.contDiff.contDiffAt.comp t smY
  have dx := (smY.differentiableAt (by simp)).hasFDerivAt
  let τ := deriv Y t
  let n := surfaceCartesianEquiv (h.normal (γ t))
  have dX : HasDerivAt Z (coordinateToEuclidean τ) t := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t dx.hasDerivAt
  have dU := H.hasFDerivAt.comp_hasDerivAt t dx.hasDerivAt
  have level : H ∘ Y =ᶠ[𝓝 t] fun _ => c := param.mono (fun b hb => (physicalHeightCovector_apply _ _).trans (congrArg Prod.fst hb))
  have mt : m ⬝ᵥ τ = 0 := (physicalHeightCovector_apply _ _).symm.trans
    (dU.unique ((hasDerivAt_const t c).congr_of_eventuallyEq level))
  have nt : n ⬝ᵥ τ = 0 := by
    rw [dotProduct_comm,←disk_cartesian_inner]
    exact A.filled_leaf_parameter_tangents_are_orthogonal finer regular xr h.normal h.orthogonal ℝ γ t _ cg dx 1
  have dF := (h.differential ℝ γ t _ cg dx).hasDerivAt
  have df := H.hasFDerivAt.comp_hasDerivAt t dF
  have coordF : H ∘ (h.primitive ∘ γ) =ᶠ[𝓝 t] id := param.mono (fun b hb => (physicalHeightCovector_apply _ _).trans (congrArg Prod.snd hb))
  have one := df.unique ((hasDerivAt_id t).congr_of_eventuallyEq coordF)
  have minus : -(m ⬝ᵥ (n ⨯₃ τ)) = 1 := by
    simpa only [n,τ,H,deriv,ContinuousLinearMap.comp_apply,_root_.neg_apply,physicalHeightCovector_apply,
      rawCrossContinuous_apply,dotProduct_neg] using! one
  have ab : |m ⬝ᵥ (n ⨯₃ τ)| = 1 := by rw [show m ⬝ᵥ (n ⨯₃ τ) = -1 by linarith only [minus]]; norm_num
  refine ⟨sZ,?_⟩
  rw [dX.deriv,←true_conormal_speed_on_plane n m τ nt mt]
  exact ab
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.true_velocity_in_conjugate_height_on_an_actual_slice
