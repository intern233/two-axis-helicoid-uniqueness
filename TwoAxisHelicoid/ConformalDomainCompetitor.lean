import TwoAxisHelicoid.EuclideanPlateauCompetitor
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.SmoothExtension
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.PositiveDomain
import Mathlib.Tactic.Module

/-!
Nonemptiness of the spanning competitor class of the Plateau problem in
an arbitrary manifold, from an actual filling.

A disk with a smooth extension (equivalently, smooth up to the boundary)
whose trace is the prescribed loop is a finite-area spanning competitor:
its Lipschitz bound for the Riemannian distance is proved from the smooth
extension. For an open subset of Euclidean space, an explicit smooth cone
filling exists whenever all segments from one centre to the loop lie in
the open set. No compactness of the ambient manifold is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A Lipschitz disk with the prescribed trace is a spanning competitor. -/
theorem spanningDiskCompetitors_nonempty_of_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ,E) M)
    {γ : freeLoop M} {v : C(closedDisk,M)} (trace : diskTrace v=γ) {L : ℝ≥0}
    (lipschitz : ∀ z w : closedDisk,riemannianEDistOf g (v z) (v w)≤(L : ℝ≥0∞)*edist z w) :
    (spanningDiskCompetitors g γ).Nonempty :=
  ⟨v,trace,L,lipschitz⟩

/-- A disk with a smooth extension and the prescribed trace is a spanning
competitor; the Lipschitz bound is derived from the extension. -/
theorem spanningDiskCompetitors_nonempty_of_smoothDiskExtension
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) {γ : freeLoop M} {v : C(closedDisk,M)} {V : ℂ → M}
    (extension : SmoothDiskExtension (E := E) v V) (trace : diskTrace v=γ) :
    (spanningDiskCompetitors g γ).Nonempty :=
  ⟨v,trace,extension.lipschitz g⟩

/-- A disk which is smooth up to the boundary and has the prescribed trace
is a spanning competitor. -/
theorem spanningDiskCompetitors_nonempty_of_smoothUpToBoundary [CompleteSpace E]
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) {γ : freeLoop M} {v : C(closedDisk,M)}
    (smooth : DiskSmoothUpToBoundary (E := E) v) (trace : diskTrace v=γ) :
    (spanningDiskCompetitors g γ).Nonempty := by
  obtain ⟨V,extension⟩ := (diskSmoothUpToBoundary_iff_exists_smoothDiskExtension v).mp smooth
  exact spanningDiskCompetitors_nonempty_of_smoothDiskExtension g extension trace

end General

/-- In an open subset of Euclidean space, a smooth loop admits a spanning
competitor whenever every segment from a fixed centre to the loop lies in
the open set: the explicit smooth cone filling stays in the open set. -/
theorem open_subset_star_filling_competitor
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (g : SmoothRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U) {γ : freeLoop U}
    (smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (fun t : ℝ => γ (t:loopCircle)))
    (c : EuclideanSpace ℝ (Fin 3))
    (star : ∀ θ,segment ℝ c (γ θ : EuclideanSpace ℝ (Fin 3))⊆U) :
    (spanningDiskCompetitors g γ).Nonempty := by
  let γE : freeLoop (EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun θ => (γ θ : EuclideanSpace ℝ (Fin 3))-c,
      (continuous_subtype_val.comp γ.continuous).sub continuous_const⟩
  have smoothE : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun t : ℝ => γE (t:loopCircle)) :=
    (contMDiff_subtype_val.comp smooth).sub contMDiff_const
  let W : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => c+euclideanSmoothLoopFilling γE z
  have smoothW : ContDiff ℝ ∞ W :=
    contDiff_const.add (euclideanSmoothLoopFilling_smooth γE smoothE)
  have member (z : ℂ) : W z∈U := by
    obtain ⟨θ,hθ⟩ : ∃ θ,radialLoopExtension γE z=γE θ := by
      unfold radialLoopExtension
      split_ifs <;> exact ⟨_,rfl⟩
    let χ : ContDiffBump (0:ℂ) := default
    have t0 : 0≤1-χ ((4:ℝ) • z) := sub_nonneg.mpr χ.le_one
    apply star θ
    refine ⟨χ ((4:ℝ) • z),1-χ ((4:ℝ) • z),χ.nonneg,t0,by ring,?_⟩
    change χ ((4:ℝ) • z) • c+(1-χ ((4:ℝ) • z)) • (γ θ : EuclideanSpace ℝ (Fin 3))=
      c+(1-χ ((4:ℝ) • z)) • radialLoopExtension γE z
    rw [hθ]
    change _=c+(1-χ ((4:ℝ) • z)) • ((γ θ : EuclideanSpace ℝ (Fin 3))-c)
    module
  let Wsub : ℂ → U := fun z => ⟨W z,member z⟩
  have smoothSub : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ Wsub := by
    rw [← DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff U Wsub]
    exact smoothW.contMDiff
  let v : C(closedDisk,U) := ⟨fun z => Wsub z,smoothSub.continuous.comp continuous_subtype_val⟩
  have extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) v Wsub :=
    ⟨fun _ => rfl,univ,isOpen_univ,subset_univ _,smoothSub.contMDiffOn⟩
  have trace : diskTrace v=γ := by
    apply ContinuousMap.ext
    intro θ
    apply Subtype.ext
    change c+euclideanSmoothLoopFilling γE (diskBoundary θ : ℂ)=(γ θ : EuclideanSpace ℝ (Fin 3))
    rw [euclideanSmoothLoopFilling_boundary]
    change c+((γ θ : EuclideanSpace ℝ (Fin 3))-c)=_
    abel
  exact spanningDiskCompetitors_nonempty_of_smoothDiskExtension g extension trace

/-- The finite-competitor hypothesis of the conformal domain Plateau
problem holds for a smooth embedded loop as soon as some centre sees the
whole loop inside the domain along segments. -/
theorem canonical_domain_star_filling_competitor {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    (c : EuclideanSpace ℝ (Fin 3))
    (star : ∀ θ,segment ℝ c (γU θ : EuclideanSpace ℝ (Fin 3))⊆U) :
    (spanningDiskCompetitors (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU).Nonempty :=
  open_subset_star_filling_competitor _ hγ.smooth c star

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spanningDiskCompetitors_nonempty_of_lipschitz
#print axioms TwoAxisHelicoid.spanningDiskCompetitors_nonempty_of_smoothDiskExtension
#print axioms TwoAxisHelicoid.spanningDiskCompetitors_nonempty_of_smoothUpToBoundary
#print axioms TwoAxisHelicoid.open_subset_star_filling_competitor
#print axioms TwoAxisHelicoid.canonical_domain_star_filling_competitor
