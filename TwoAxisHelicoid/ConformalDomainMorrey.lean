import TwoAxisHelicoid.ConformalDomainChristoffel
import TwoAxisHelicoid.ConformalBarrierMaximum
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.Existence
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.BoundaryRegularity
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.DiskLocality
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.SmoothExtension
import Mathlib.Tactic.Module

/-!
Actual Morrey disks of the complete conformal domain metric `δ⁻² g` on
`U = {δ > 0}`.

Every such disk with a smooth extension is Euclidean conformal, smooth,
and satisfies, in Euclidean coordinates, the harmonic map equation of
`δ⁻² g` (derived from its actual tension and the actual chart Christoffel
symbols). Under the mean-convex collar hypotheses of
`TwoAxisHelicoid.conformal_barrier_disk_stays_in_core`, a Morrey disk spanning a
smooth embedded loop in `{δ = 1}` lies in `{δ = 1}`, and its extension
is Euclidean harmonic and conformal on the open disk.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Bundle Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Topology InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- The Laplacian on the parameter plane in terms of second directional
derivatives. -/
theorem laplacian_eq_planeSecondPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {z : ℂ} (smooth : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z=planeSecondPartial f z 1+planeSecondPartial f z Complex.I := by
  have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) z
  rw [h,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have part (e : ℂ) : planeSecondPartial f z e=fderiv ℝ (fderiv ℝ f) z e e := by
    unfold planeSecondPartial
    rw [fderiv_clm_apply hdiff (differentiableAt_const e)]
    simp
  rw [part,part]
  simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {δ : V → ℝ} (hδ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens V) (hU : ∀ x : V,x∈U ↔ 0<δ x)

/-- An actual Morrey disk of the conformal domain metric, written in
Euclidean coordinates: smoothness, conformality and the harmonic map
equation of `δ⁻² g`. -/
theorem canonical_domain_morrey_bridge {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := V) q Q) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    ContDiffAt ℝ 2 (fun w => (Q w : V)) z ∧
    (⟪fderiv ℝ (fun w => (Q w : V)) z 1,fderiv ℝ (fun w => (Q w : V)) z Complex.I⟫=0 ∧
      ‖fderiv ℝ (fun w => (Q w : V)) z 1‖=‖fderiv ℝ (fun w => (Q w : V)) z Complex.I‖) ∧
    planeSecondPartial (fun w => (Q w : V)) z 1+
        planeSecondPartial (fun w => (Q w : V)) z Complex.I=
      (2*fderiv ℝ δ (Q z) (fderiv ℝ (fun w => (Q w : V)) z 1)/δ (Q z))•
          fderiv ℝ (fun w => (Q w : V)) z 1+
        (2*fderiv ℝ δ (Q z) (fderiv ℝ (fun w => (Q w : V)) z Complex.I)/δ (Q z))•
          fderiv ℝ (fun w => (Q w : V)) z Complex.I-
        ((‖fderiv ℝ (fun w => (Q w : V)) z 1‖^2+
            ‖fderiv ℝ (fun w => (Q w : V)) z Complex.I‖^2)/δ (Q z))•
          (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ δ (Q z)) := by
  have hQ0 := hQ
  obtain ⟨_,N,openN,inN,smoothQ⟩ := hQ0
  have inside : z∈N := inN (ball_subset_closedBall hz)
  have smoothAt : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ Q z := smoothQ.contMDiffAt (openN.mem_nhds inside)
  have smoothVal : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ (fun w => (Q w : V)) z :=
    contMDiff_subtype_val.contMDiffAt.comp z smoothAt
  have smoothU : ContDiffAt ℝ 2 (fun w => (Q w : V)) z :=
    (contMDiffAt_iff_contDiffAt.mp smoothVal).of_le (by norm_num)
  have partials (e : ℂ) : diskMapPartial (E := V) Q z e=fderiv ℝ (fun w => (Q w : V)) z e := by
    rw [← diskMapPartial_open_inclusion U Q z e]
    unfold diskMapPartial
    rw [mfderiv_eq_fderiv]
    rfl
  have nonzero : δ (Q z)≠0 := ((hU _).mp (Q z).2).ne'
  have scaleNonzero : (δ (Q z))⁻¹^2≠0 := pow_ne_zero 2 (inv_ne_zero nonzero)
  -- Conformality.
  have conf := (diskMapConformalAt_congr_of_eventuallyEq
    (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
    (hQ.eventuallyEq_diskExtension hz)).mpr (hq.conformal z hz)
  obtain ⟨orth,equal⟩ := conf
  rw [canonicalPositiveDomainMetric_inner] at orth
  rw [canonicalPositiveDomainMetric_inner,canonicalPositiveDomainMetric_inner] at equal
  have orth' : (δ (Q z))⁻¹^2*⟪fderiv ℝ (fun w => (Q w : V)) z 1,
      fderiv ℝ (fun w => (Q w : V)) z Complex.I⟫=0 := by
    rw [← partials,← partials]
    exact orth
  have equal' : (δ (Q z))⁻¹^2*⟪fderiv ℝ (fun w => (Q w : V)) z 1,fderiv ℝ (fun w => (Q w : V)) z 1⟫=
      (δ (Q z))⁻¹^2*⟪fderiv ℝ (fun w => (Q w : V)) z Complex.I,
        fderiv ℝ (fun w => (Q w : V)) z Complex.I⟫ := by
    rw [← partials,← partials]
    exact equal
  have orthogonal : ⟪fderiv ℝ (fun w => (Q w : V)) z 1,fderiv ℝ (fun w => (Q w : V)) z Complex.I⟫=0 :=
    (mul_eq_zero.mp orth').resolve_left scaleNonzero
  have equalInner := mul_left_cancel₀ scaleNonzero equal'
  have equalNorm : ‖fderiv ℝ (fun w => (Q w : V)) z 1‖=‖fderiv ℝ (fun w => (Q w : V)) z Complex.I‖ := by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at equalInner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp equalInner
  refine ⟨smoothU,⟨orthogonal,equalNorm⟩,?_⟩
  -- The harmonic map equation.
  have tension : diskMapTension (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
      Q z=0 :=
    (diskMapTension_congr_of_eventuallyEq
      (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
      (hQ.eventuallyEq_diskExtension hz)).trans (hq.harmonic z hz)
  have formula := chart_planarTension
    (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
    (smoothAt.of_le (by norm_num)) (a := Q z) (mem_chart_source V (Q z))
  have planar : planarTension (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
      Q z=0 := tension
  have hX : (extChartAt 𝓘(ℝ,V) (Q z)) ∘ Q=fun w => (Q w : V) :=
    funext fun w => opens_model_extChartAt_apply U (Q z) (Q w)
  dsimp only at formula
  rw [planar,map_zero,hX] at formula
  rw [canonical_domain_christoffel_contraction hδ U hU (Q z) (Q z),
    canonical_domain_christoffel_contraction hδ U hU (Q z) (Q z),
    laplacian_eq_planeSecondPartial smoothU,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at formula
  linear_combination (norm := module) -formula

/-- A Morrey disk of the conformal domain metric spanning a loop in
`{δ = 1}` stays in `{δ = 1}` when the collar is mean convex; its smooth
extension is then Euclidean harmonic and conformal on the open disk. -/
theorem canonical_domain_barrier_morrey (hdim : Module.finrank ℝ V=3)
    (compact : IsCompact (closure (U : Set V)))
    (atMostOne : ∀ x,δ x≤1)
    (collar : ∀ x,0<δ x → δ x<1 → fderiv ℝ δ x≠0)
    (meanConvex : ∀ x,0<δ x → δ x<1 → ∀ w₁ w₂ : V,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
      fderiv ℝ δ x w₁=0 → fderiv ℝ δ x w₂=0 →
      fderiv ℝ (fderiv ℝ δ) x w₁ w₁+fderiv ℝ (fderiv ℝ δ) x w₂ w₂≤0)
    (γU : freeLoop U) (hγ : IsSmoothEmbeddedLoop (E := V) γU) (onCore : ∀ θ,δ (γU θ)=1)
    (finite : (spanningDiskCompetitors
      (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) γU).Nonempty) :
    ∃ (q : C(closedDisk,U)) (Q : ℂ → U),
      IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) γU q ∧
      SmoothDiskExtension (E := V) q Q ∧
      (∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1) ∧
      ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : V)) z ∧
        ⟪fderiv ℝ (fun w => (Q w : V)) z 1,fderiv ℝ (fun w => (Q w : V)) z Complex.I⟫=0 ∧
        ‖fderiv ℝ (fun w => (Q w : V)) z 1‖=‖fderiv ℝ (fun w => (Q w : V)) z Complex.I‖ := by
  obtain ⟨complete,regular⟩ :=
    canonicalPositiveDomainMetric_complete_homogeneous (euclideanMetric (E := V)) hδ U hU compact hdim
  obtain ⟨q,hq⟩ := exists_morrey_disk _ complete regular γU hγ finite
  obtain ⟨Q,hQ⟩ := hq.exists_smooth_extension _ hdim hγ
  have bridge (z : ℂ) (hz : z∈ball (0:ℂ) 1) := canonical_domain_morrey_bridge hδ U hU hq hQ hz
  have smoothδ : ContDiff ℝ 2 δ := (contMDiff_iff_contDiff.mp hδ).of_le (by norm_num)
  have continuousU : ContinuousOn (fun w => (Q w : V)) (closedBall 0 1) := by
    obtain ⟨_,N,_,inN,smoothQ⟩ := id hQ
    exact continuous_subtype_val.comp_continuousOn (smoothQ.continuousOn.mono inN)
  have positive : ∀ z∈closedBall (0:ℂ) 1,0<δ (Q z) := fun z _ => (hU _).mp (Q z).2
  have boundary : ∀ z∈sphere (0:ℂ) 1,δ (Q z)=1 := by
    intro z hz
    have hz1 : ‖z‖=1 := by simpa using hz
    let c : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz1⟩
    obtain ⟨θ,hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
    have hb : (diskBoundary θ : ℂ)=z := by
      have hc := congrArg (fun x : Circle => (x : ℂ)) hθ
      simpa only [AddCircle.homeomorphCircle_apply] using! hc
    obtain ⟨σ,_,hσ⟩ := hq.trace
    have hv := congrArg (fun f : freeLoop U => f θ) hσ
    change q (diskBoundary θ)=γU (σ θ) at hv
    have hQq : Q z=q (diskBoundary θ) := by
      have h := hQ.1 (diskBoundary θ)
      rw [hb] at h
      exact h
    rw [hQq,hv]
    exact onCore (σ θ)
  have core := conformal_barrier_disk_stays_in_core smoothδ atMostOne collar meanConvex continuousU
    (fun z hz => (bridge z hz).1) positive boundary (fun z hz => (bridge z hz).2.1)
    (fun z hz => (bridge z hz).2.2)
  refine ⟨q,Q,hq,hQ,core,fun z hz => ⟨⟨(bridge z hz).1,?_⟩,(bridge z hz).2.1⟩⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have maximum : IsLocalMax δ (Q w) := Filter.Eventually.of_forall (fun x => by
    rw [core w (ball_subset_closedBall hw)]
    exact atMostOne x)
  have critical : fderiv ℝ δ (Q w)=0 := maximum.fderiv_eq_zero
  rw [laplacian_eq_planeSecondPartial (bridge w hw).1,(bridge w hw).2.2,critical]
  simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.laplacian_eq_planeSecondPartial
#print axioms TwoAxisHelicoid.canonical_domain_morrey_bridge
#print axioms TwoAxisHelicoid.canonical_domain_barrier_morrey
