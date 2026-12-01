import TwoAxisHelicoid.HarmonicCircleHomeomorph
import TwoAxisHelicoid.DiskMoebiusCircleLift
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.SmoothExtension

/-!
Radó's theorem for Morrey disks in an open subset of space (the F6 Morrey
disks of the conformal domain metric).

A Morrey disk `q` with smooth extension `Q` into an open set `U ⊆ 𝔼`, whose
spatial extension is Euclidean harmonic in the open disk (as for the F6 disks
in the flat core, `IsTubeRegionBarrier.stable_disk`), and whose boundary loop
projects under a real linear map `P : 𝔼 → ℂ` onto the unit circle with the
standard parameter, is an embedded graph over the open unit disk with
injective derivative everywhere: no interior branch points.

The proof is the one of `euclidean_morrey_circle_projection_graph`
(EuclideanMorreyCircleGraph), with the Euclidean Morrey hypotheses replaced
by harmonicity and the general weakly monotone trace. It reuses
`harmonic_monotone_circle_homeomorph`, `harmonic_monotone_circle_full_rank`
(HarmonicCircleHomeomorph, HarmonicCircleFullRank) and
`circle_map_add_circle_parameter` (DiskMoebiusCircleLift).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Function Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The weakly monotone trace of a Morrey disk in an open subset of space,
as a real lift on the parameter circle `t ↦ circleMap 0 1 (2πt)`. -/
theorem tube_morrey_trace_real_phase {U : TopologicalSpace.Opens 𝔼}
    {g : SmoothRiemannianMetric 𝓘(ℝ,𝔼) U} {γ : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk g γ q) {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q) :
    ∃ ψ₀ : ℝ → ℝ,Continuous ψ₀ ∧
      ((Monotone ψ₀ ∧ ∀ t,ψ₀ (t+1)=ψ₀ t+1) ∨ (Antitone ψ₀ ∧ ∀ t,ψ₀ (t+1)=ψ₀ t-1)) ∧
      ∀ t : ℝ,Q (circleMap 0 1 (2*Real.pi*t))=γ (ψ₀ t : loopCircle) := by
  obtain ⟨σ,⟨ψ₀,continuousψ,lift,sign⟩,trace⟩ := hq.trace
  refine ⟨ψ₀,continuousψ,sign,fun t => ?_⟩
  have value : q (diskBoundary (t:loopCircle))=γ (σ (t:loopCircle)) :=
    congrArg (fun F : freeLoop U => F (t:loopCircle)) trace
  rw [circle_map_add_circle_parameter t,lift t]
  have point : ((diskBoundary (t:loopCircle) : closedDisk) : ℂ)=
      (AddCircle.toCircle (t:loopCircle) : ℂ) := rfl
  rw [←point,hQ.1 (diskBoundary (t:loopCircle))]
  exact value

/-- **Radó for F6 Morrey disks.** A Morrey disk in an open subset of space,
harmonic in the open disk, whose boundary loop projects onto the standard unit
circle, is an embedded graph over the open unit disk without branch points. -/
theorem tube_morrey_circle_graph {U : TopologicalSpace.Opens 𝔼}
    {g : SmoothRiemannianMetric 𝓘(ℝ,𝔼) U} {γ : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk g γ q) {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : 𝔼)) z)
    (P : 𝔼 →L[ℝ] ℂ) (circle : ∀ θ : loopCircle,P (γ θ : 𝔼)=(AddCircle.toCircle θ : ℂ)) :
    ∃ e : ball (0:ℂ) 1 ≃ₜ ball (0:ℂ) 1,(∀ z,(e z : ℂ)=P (Q z : 𝔼)) ∧
      (∀ z∈ball (0:ℂ) 1,Injective (fderiv ℝ (fun w => (Q w : 𝔼)) z)) ∧
      IsEmbedding (fun z : ball (0:ℂ) 1 => (Q z : 𝔼)) := by
  obtain ⟨ψ₀,continuousψ₀,sign,boundaryValue⟩ := tube_morrey_trace_real_phase hq hQ
  let V : ℂ → 𝔼 := fun w => (Q w : 𝔼)
  let F : ℂ → ℂ := P ∘ V
  let ψ : ℝ → ℝ := fun θ => 2*Real.pi*ψ₀ (θ/(2*Real.pi))
  have positive : (0:ℝ)<2*Real.pi := Real.two_pi_pos
  have continuousV : ContinuousOn V (closedBall (0:ℂ) 1) := by
    obtain ⟨_,N,_,inside,smooth⟩ := hQ
    exact (continuous_subtype_val.comp_continuousOn smooth.continuousOn).mono inside
  have continuousF : ContinuousOn F (closedBall 0 1) :=
    P.continuous.comp_continuousOn continuousV
  have harmonicF : HarmonicOnNhd F (ball 0 1) := fun z hz => (harmonic z hz).comp_CLM P
  have continuousψ : Continuous ψ :=
    continuous_const.mul (continuousψ₀.comp (continuous_id.div_const _))
  have boundary : ∀ θ,F (circleMap 0 1 θ)=circleMap 0 1 (ψ θ) := by
    intro θ
    have scale : 2*Real.pi*(θ/(2*Real.pi))=θ := by field_simp
    have value := boundaryValue (θ/(2*Real.pi))
    rw [scale] at value
    change P ((Q (circleMap 0 1 θ) : 𝔼))=circleMap 0 1 (2*Real.pi*ψ₀ (θ/(2*Real.pi)))
    rw [value,circle]
    exact (circle_map_add_circle_parameter (ψ₀ (θ/(2*Real.pi)))).symm
  have shift (θ : ℝ) : (θ+2*Real.pi)/(2*Real.pi)=θ/(2*Real.pi)+1 := by field_simp
  have orientation : (Monotone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ+2*Real.pi) ∨
      (Antitone ψ ∧ ∀ θ,ψ (θ+2*Real.pi)=ψ θ-2*Real.pi) := by
    rcases sign with ⟨mono,period⟩ | ⟨anti,period⟩
    · left
      refine ⟨fun a b ordered => ?_,fun θ => ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (mono (div_le_div_of_nonneg_right ordered positive.le)) positive.le
      · change 2*Real.pi*ψ₀ ((θ+2*Real.pi)/(2*Real.pi))=
          2*Real.pi*ψ₀ (θ/(2*Real.pi))+2*Real.pi
        rw [shift,period]
        ring
    · right
      refine ⟨fun a b ordered => ?_,fun θ => ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (anti (div_le_div_of_nonneg_right ordered positive.le)) positive.le
      · change 2*Real.pi*ψ₀ ((θ+2*Real.pi)/(2*Real.pi))=
          2*Real.pi*ψ₀ (θ/(2*Real.pi))-2*Real.pi
        rw [shift,period]
        ring
  obtain ⟨e,he⟩ :=
    harmonic_monotone_circle_homeomorph continuousF harmonicF continuousψ orientation boundary
  have rank : ∀ z∈ball (0:ℂ) 1,Injective (fderiv ℝ V z) := by
    intro z hz
    have full := harmonic_monotone_circle_full_rank continuousF harmonicF continuousψ
      orientation boundary hz
    have differentiable : DifferentiableAt ℝ V z :=
      (harmonic z hz).1.differentiableAt (by norm_num)
    have chain : fderiv ℝ F z=P.comp (fderiv ℝ V z) :=
      (P.hasFDerivAt.comp z differentiable.hasFDerivAt).fderiv
    rw [chain,ContinuousLinearMap.coe_comp] at full
    exact Injective.of_comp full
  refine ⟨e,fun z => he z,rank,?_⟩
  have continuousU : Continuous (fun z : ball (0:ℂ) 1 => V z) :=
    continuousV.comp_continuous continuous_subtype_val (fun z => ball_subset_closedBall z.2)
  apply IsEmbedding.of_comp continuousU P.continuous
  have equal : (P ∘ fun z : ball (0:ℂ) 1 => V z)=(Subtype.val ∘ e) := by
    funext z
    exact (he z).symm
  rw [equal]
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_morrey_trace_real_phase
#print axioms TwoAxisHelicoid.tube_morrey_circle_graph
