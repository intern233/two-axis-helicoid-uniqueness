import TwoAxisHelicoid.ConformalDomainStability
import TwoAxisHelicoid.HarmonicClosedDiskHull
import TwoAxisHelicoid.HarmonicStrictDiskHull
import TwoAxisHelicoid.EuclideanMorreyHull

/-!
Halfspace, slab and ball confinement of an actual Morrey disk of the
complete conformal domain metric `δ⁻² g` on `U = {δ > 0}` whose smooth
extension is Euclidean harmonic.

Every boundary point of the smooth extension lies on the prescribed loop
(the trace is a weakly monotone reparametrization). Since the extension
is continuous on the closed disk and Euclidean harmonic inside, every
affine functional is bounded on the closed disk by its values on the
loop. Hence a closed halfspace, slab or ball containing the loop contains
the whole closed disk.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Every boundary point of a smooth extension of a Morrey disk lies on
the prescribed boundary loop, including collapsed phase intervals. -/
theorem morrey_extension_boundary_mem_range {g : SmoothRiemannianMetric 𝓘(ℝ,E) M}
    {γ : freeLoop M} {u : C(closedDisk,M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (extension : SmoothDiskExtension (E := E) u U) {z : ℂ} (boundary : z∈sphere (0:ℂ) 1) :
    U z∈range γ := by
  let ξ : Circle := ⟨z,boundary⟩
  obtain ⟨θ,hθ⟩ := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective ξ
  have boundaryParameter : (diskBoundary θ:ℂ)=z := by
    have equal := congrArg (fun q : Circle => (q:ℂ)) hθ
    simpa only [AddCircle.homeomorphCircle_apply] using! equal
  obtain ⟨σ,_,trace⟩ := hu.trace
  refine ⟨σ θ,?_⟩
  have value : u (diskBoundary θ)=γ (σ θ) := congrArg (fun F : freeLoop _ => F θ) trace
  rw [←boundaryParameter]
  exact (extension.1 (diskBoundary θ)).trans value |>.symm

end General

/-- The Euclidean coordinates of a smooth disk extension into an open
subset are continuous on the closed disk. -/
theorem canonical_domain_extension_continuousOn
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {q : C(closedDisk,U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) :
    ContinuousOn (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) (closedBall (0:ℂ) 1) := by
  obtain ⟨_,N,_,inN,smoothQ⟩ := hQ
  exact continuous_subtype_val.comp_continuousOn (smoothQ.continuousOn.mono inN)

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- A Morrey disk of the conformal domain metric with Euclidean harmonic
extension stays in every closed halfspace containing its boundary loop. -/
theorem canonical_domain_morrey_halfspace {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {C : ℝ}
    (boundary : ∀ θ,L (γU θ : EuclideanSpace ℝ (Fin 3))≤C) :
    ∀ z∈closedBall (0:ℂ) 1,L (Q z : EuclideanSpace ℝ (Fin 3))≤C := by
  apply harmonic_closed_disk_linear_bound zero_lt_one (canonical_domain_extension_continuousOn hQ)
    harmonic L
  intro z hz
  obtain ⟨θ,equal⟩ := morrey_extension_boundary_mem_range hq hQ hz
  show L (Q z : EuclideanSpace ℝ (Fin 3))≤C
  rw [←equal]
  exact boundary θ

/-- A Morrey disk of the conformal domain metric with Euclidean harmonic
extension stays in every closed slab `{|⟪V, x - c⟫| ≤ h}` containing its
boundary loop. -/
theorem canonical_domain_morrey_slab {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (V c : EuclideanSpace ℝ (Fin 3)) {h : ℝ}
    (boundary : ∀ θ,|⟪V,(γU θ : EuclideanSpace ℝ (Fin 3))-c⟫|≤h) :
    ∀ z∈closedBall (0:ℂ) 1,|⟪V,(Q z : EuclideanSpace ℝ (Fin 3))-c⟫|≤h := by
  have bound := harmonic_closed_disk_slab_bound zero_lt_one
    (canonical_domain_extension_continuousOn hQ) harmonic (innerSL ℝ V) (c := ⟪V,c⟫) (δ := h)
    (by
      intro z hz
      obtain ⟨θ,equal⟩ := morrey_extension_boundary_mem_range hq hQ hz
      show |innerSL ℝ V (Q z : EuclideanSpace ℝ (Fin 3))-⟪V,c⟫|≤h
      rw [←equal,innerSL_apply_apply,←inner_sub_right]
      exact boundary θ)
  intro z hz
  have atz := bound z hz
  rw [inner_sub_right]
  simpa only [innerSL_apply_apply] using atz

/-- A Morrey disk of the conformal domain metric with Euclidean harmonic
extension stays in every closed ball containing its boundary loop. -/
theorem canonical_domain_morrey_closed_ball {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (boundary : ∀ θ,dist (γU θ : EuclideanSpace ℝ (Fin 3)) c≤R) :
    ∀ z∈closedBall (0:ℂ) 1,dist (Q z : EuclideanSpace ℝ (Fin 3)) c≤R := by
  have nonnegative : 0≤R := dist_nonneg.trans (boundary 0)
  apply harmonic_closed_disk_ball_bound zero_lt_one nonnegative
    (canonical_domain_extension_continuousOn hQ) harmonic c
  intro z hz
  obtain ⟨θ,equal⟩ := morrey_extension_boundary_mem_range hq hQ hz
  show dist (Q z : EuclideanSpace ℝ (Fin 3)) c≤R
  rw [←equal]
  exact boundary θ

/-- A nonconstant prescribed loop gives distinct boundary values of the
smooth extension. -/
theorem canonical_domain_morrey_nonconstant_boundary {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (nonconstant : ∃ a b,γU a≠γU b) :
    ∃ x∈sphere (0:ℂ) 1,∃ y∈sphere (0:ℂ) 1,
      (Q x : EuclideanSpace ℝ (Fin 3))≠(Q y : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨a,b,different⟩ := nonconstant
  obtain ⟨σ,phase,trace⟩ := hq.trace
  obtain ⟨α,hα⟩ := weak_circle_phase_surjective phase a
  obtain ⟨β,hβ⟩ := weak_circle_phase_surjective phase b
  have value (θ : loopCircle) : Q (diskBoundary θ)=γU (σ θ) :=
    (hQ.1 (diskBoundary θ)).trans (congrArg (fun F : freeLoop _ => F θ) trace)
  refine ⟨diskBoundary α,?_,diskBoundary β,?_,?_⟩
  · exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
  · exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
  · intro equal
    apply different
    rw [← hα,← hβ,← value,← value]
    exact Subtype.ext equal

/-- The open parameter disk of a Morrey disk of the conformal domain
metric with Euclidean harmonic extension spanning a smooth embedded loop
stays strictly inside every closed ball containing the loop. -/
theorem canonical_domain_morrey_strict_ball {γU : freeLoop U}
    (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU) {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (boundary : ∀ θ,dist (γU θ : EuclideanSpace ℝ (Fin 3)) c≤R) :
    ∀ z∈ball (0:ℂ) 1,dist (Q z : EuclideanSpace ℝ (Fin 3)) c<R := by
  have nonnegative : 0≤R := dist_nonneg.trans (boundary 0)
  apply harmonic_closed_disk_strict_ball_bound zero_lt_one nonnegative
    (canonical_domain_extension_continuousOn hQ) harmonic c ?_
    (canonical_domain_morrey_nonconstant_boundary hδ U hU hq hQ
      (smooth_embedded_open_loop_nonconstant hγ))
  intro z hz
  obtain ⟨θ,equal⟩ := morrey_extension_boundary_mem_range hq hQ hz
  show dist (Q z : EuclideanSpace ℝ (Fin 3)) c≤R
  rw [←equal]
  exact boundary θ

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.morrey_extension_boundary_mem_range
#print axioms TwoAxisHelicoid.canonical_domain_extension_continuousOn
#print axioms TwoAxisHelicoid.canonical_domain_morrey_halfspace
#print axioms TwoAxisHelicoid.canonical_domain_morrey_slab
#print axioms TwoAxisHelicoid.canonical_domain_morrey_closed_ball
#print axioms TwoAxisHelicoid.canonical_domain_morrey_nonconstant_boundary
#print axioms TwoAxisHelicoid.canonical_domain_morrey_strict_ball
