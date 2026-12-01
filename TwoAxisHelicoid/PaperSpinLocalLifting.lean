import TwoAxisHelicoid.PaperSpinQuadraticTransport

/-! Positive-direction spin lifts are local along the actual curve.
An actual square-preserving line-space isomorphism over a neighborhood
transports closed lifts without choosing a global bundle identification. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 1400000
variable (L : PeriodPair) (E F : PeriodTorus L → Type*)
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L)
  (U : Set (PeriodTorus L))
  (K : {v : Bundle.TotalSpace ℂ E // v.1∈U} ≃ₜ {v : Bundle.TotalSpace ℂ F // v.1∈U})
  (hbase : ∀ v,(K v).1.1=v.1.1)
  (hμ : ∀ v,ν (K v).1=μ v.1)

include hbase hμ in
theorem localSpinIsomorphism_positiveDirectionLift
    (γ : unitInterval → PeriodTorus L) (w : unitInterval → Circle)
    (hγ : ∀ s,γ s∈U) (h : HasClosedSpinDirectionLift L E μ γ w) :
    HasClosedSpinDirectionLift L F ν γ w := by
  obtain ⟨g,hg,hc,hp⟩ := h
  have hu (s : unitInterval) : (g s).1∈U := by rw [congrFun hg s];exact hγ s
  let gu : C(unitInterval,{v : Bundle.TotalSpace ℂ E // v.1∈U}) :=
    ⟨fun s => ⟨g s,hu s⟩,g.continuous.subtype_mk hu⟩
  let f : C(unitInterval,Bundle.TotalSpace ℂ F) :=
    ⟨fun s => (K (gu s)).1,continuous_subtype_val.comp (K.continuous.comp gu.continuous)⟩
  have hgu : gu 1=gu 0 := Subtype.ext hc
  refine ⟨f,?_,?_,?_⟩
  · funext s
    exact (hbase (gu s)).trans (congrFun hg s)
  · exact congrArg (fun v => (K v).1) hgu
  · intro s
    obtain ⟨r,hr,he⟩ := hp s
    refine ⟨r,hr,?_⟩
    change (show ℂ →L[ℂ] ℂ from (ν (K (gu s)).1).2) (w s : ℂ)=(r:ℂ)
    rw [hμ]
    exact he

include hbase hμ in
theorem localSpinIsomorphism_positiveDirectionLift_iff
    (γ : unitInterval → PeriodTorus L) (w : unitInterval → Circle)
    (hγ : ∀ s,γ s∈U) :
    HasClosedSpinDirectionLift L E μ γ w ↔ HasClosedSpinDirectionLift L F ν γ w := by
  refine ⟨localSpinIsomorphism_positiveDirectionLift L E F μ ν U K hbase hμ γ w hγ,?_⟩
  apply localSpinIsomorphism_positiveDirectionLift L F E ν μ U K.symm
  · intro v
    have h := hbase (K.symm v)
    rw [K.apply_symm_apply] at h
    exact h.symm
  · intro v
    have h := hμ (K.symm v)
    rw [K.apply_symm_apply] at h
    exact h.symm
  · exact hγ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localSpinIsomorphism_positiveDirectionLift_iff
