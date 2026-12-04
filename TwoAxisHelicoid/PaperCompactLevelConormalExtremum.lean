import TwoAxisHelicoid.PaperClosedLevelConormalCriticalPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Matrix Function Filter Metric Topology
open scoped Topology ContDiff

/-- A true compact component of a height level must include a critical
point, by maximizing the globally defined conjugate height on that component. -/
theorem compact_physical_level_component_has_critical_point {M : Type} [TopologicalSpace M]
    (X : M → RawSpatialCoordinates) (N : M → E3) (F : M → RawSpatialCoordinates) (cF : Continuous F)
    (law : ∀ (γ : ℝ → M) t (D : ℝ →L[ℝ] RawSpatialCoordinates), ContinuousAt γ t →
      HasFDerivAt (X ∘ γ) D t → HasFDerivAt (fun w => F (γ w))
        ((-(rawCrossContinuous (surfaceCartesianEquiv (N (γ t))))).comp D) t)
    (m : RawSpatialCoordinates) (z : ℝ) (p : M) (height : m ⬝ᵥ X p = z)
    (compact : IsCompact (connectedComponentIn {q | m ⬝ᵥ X q = z} p))
    (arc : ∀ q∈connectedComponentIn {q | m ⬝ᵥ X q = z} p, surfaceCartesianEquiv (N q) ⨯₃ m ≠ 0 →
      ∃ (γ : ℝ → M) (τ : RawSpatialCoordinates) (δ : ℝ), γ 0 = q ∧ 0 < δ ∧ ContinuousOn γ (ball 0 δ) ∧
        (∀ t∈ball 0 δ, m ⬝ᵥ X (γ t) = m ⬝ᵥ X q) ∧ HasDerivAt (X ∘ γ) τ 0 ∧ τ ≠ 0 ∧
        surfaceCartesianEquiv (N q) ⬝ᵥ τ = 0) :
    ∃ q∈connectedComponentIn {q | m ⬝ᵥ X q = z} p, surfaceCartesianEquiv (N q) ⨯₃ m = 0 := by
  let L := {q | m ⬝ᵥ X q = z}
  let K := connectedComponentIn L p
  let H := physicalHeightCovector m
  let f := H ∘ F
  have cf : Continuous f := H.continuous.comp cF
  obtain ⟨q,kq,max⟩ := compact.exists_isMaxOn ⟨p,mem_connectedComponentIn height⟩ cf.continuousOn
  by_contra! bad
  obtain ⟨γ,τ,δ,base,dp,cγ,level,der,reg,orth⟩ := arc q kq (bad q kq)
  have g0 : 0 ∈ ball (0:ℝ) δ := mem_ball_self dp
  have small := ball_mem_nhds (0 : ℝ) dp
  have full : γ '' ball 0 δ ⊆ K := by
    change γ '' ball 0 δ ⊆ connectedComponentIn L p
    rw [connectedComponentIn_eq kq]
    exact (isPreconnected_ball.image γ cγ).subset_connectedComponentIn ⟨0,g0,base⟩
      (by rintro _ ⟨t,ht,rfl⟩; exact (level t ht).trans (connectedComponentIn_subset L p kq))
  have maximum : IsLocalMax (f ∘ γ) 0 := by
    filter_upwards [small] with t ht
    exact (max (full ⟨t,ht,rfl⟩)).trans_eq (congrArg f base).symm
  have dF := (law γ 0 _ ((cγ 0 g0).continuousAt small) der.hasFDerivAt).hasDerivAt
  have D := H.hasFDerivAt.comp_hasDerivAt 0 dF
  have df : HasDerivAt (f ∘ γ) (-(m ⬝ᵥ (surfaceCartesianEquiv (N q) ⨯₃ τ))) 0 := by
    simpa only [f,H,Function.comp_def,base,ContinuousLinearMap.comp_apply,_root_.neg_apply,
      physicalHeightCovector_apply,dotProduct_neg,rawCrossContinuous_apply,
      ContinuousLinearMap.toSpanSingleton_apply,one_smul] using! D
  have van := neg_eq_zero.mp (maximum.hasDerivAt_eq_zero df)
  have same : (H ∘ (X ∘ γ)) =ᶠ[𝓝 0] fun _ => m ⬝ᵥ X q :=
    eventually_of_mem small (fun t ht => (physicalHeightCovector_apply _ _).trans (level t ht))
  have vanH := (H.hasFDerivAt.comp_hasDerivAt 0 der).unique
    ((hasDerivAt_const 0 _).congr_of_eventuallyEq same)
  exact bad q kq (raw_flux_level_cross_zero τ _ m reg orth ((physicalHeightCovector_apply _ _).symm.trans vanH) van)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_physical_level_component_has_critical_point
