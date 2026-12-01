import TwoAxisHelicoid.EuclideanMorreyHull
import TwoAxisHelicoid.EuclideanMorreySmooth
import TwoAxisHelicoid.HarmonicCircleHomeomorph
import TwoAxisHelicoid.DiskMoebiusCircleLift

/-!
Radó's theorem for the actual ordinary Euclidean Morrey disk.

If a smooth embedded boundary loop projects, under a continuous real
linear map to `ℂ`, onto the unit circle with its standard parameter, then
the actual Morrey disk spanning it has no interior branch points and its
open parameter disk is embedded as a graph over the open unit disk.

The boundary phase of the Morrey trace is only weakly monotone, so
collapsed boundary arcs are allowed; accordingly nothing is claimed about
the closed parameter disk. Nothing is claimed about avoiding any other
surface.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Function Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology

/-- The actual weakly monotone trace of a Morrey disk, written as a real
lift on the parameter circle `t ↦ circleMap 0 1 (2πt)`. -/
theorem morrey_trace_real_phase
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U) :
    ∃ ψ₀ : ℝ → ℝ, Continuous ψ₀ ∧
      ((Monotone ψ₀ ∧ ∀ t, ψ₀ (t+1)=ψ₀ t+1) ∨ (Antitone ψ₀ ∧ ∀ t, ψ₀ (t+1)=ψ₀ t-1)) ∧
      ∀ t : ℝ, U (circleMap 0 1 (2*Real.pi*t))=γ (ψ₀ t : loopCircle) := by
  obtain ⟨σ,⟨ψ₀,continuousψ,lift,sign⟩,trace⟩ := hu.trace
  refine ⟨ψ₀,continuousψ,sign,fun t => ?_⟩
  have value : u (diskBoundary (t:loopCircle))=γ (σ (t:loopCircle)) :=
    congrArg (fun F : freeLoop _ => F (t:loopCircle)) trace
  rw [circle_map_add_circle_parameter t,lift t]
  have point : ((diskBoundary (t:loopCircle) : closedDisk) : ℂ)=
      (AddCircle.toCircle (t:loopCircle) : ℂ) := rfl
  rw [←point,extension.1 (diskBoundary (t:loopCircle))]
  exact value

/-- Radó's theorem for the actual Euclidean Morrey disk. The Morrey
disk is constructed from the boundary loop; its harmonic projection is
an actual homeomorphism of the open unit disk, the actual spatial
derivative is injective at every interior parameter, and the open
parameter disk is topologically embedded. -/
theorem euclidean_morrey_circle_projection_graph
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (smoothEmbedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (circle : ∀ θ : loopCircle, P (γ θ)=(AddCircle.toCircle θ : ℂ)) :
    ∃ (u : C(closedDisk,EuclideanSpace ℝ (Fin 3))) (U : ℂ → EuclideanSpace ℝ (Fin 3))
      (e : ball (0:ℂ) 1 ≃ₜ ball (0:ℂ) 1),
      IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u ∧
      SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U ∧
      (∀ z, (e z : ℂ)=P (U z)) ∧
      (∀ z∈ball (0:ℂ) 1, Injective (fderiv ℝ U z)) ∧
      IsEmbedding (fun z : ball (0:ℂ) 1 => U z) := by
  obtain ⟨u,U,hu,extension⟩ := euclidean_morrey_smooth_disk_exists γ smoothEmbedded
  obtain ⟨ψ₀,continuousψ₀,sign,boundaryValue⟩ := morrey_trace_real_phase hu extension
  let F : ℂ → ℂ := P ∘ U
  let ψ : ℝ → ℝ := fun θ => 2*Real.pi*ψ₀ (θ/(2*Real.pi))
  have positive : (0:ℝ)<2*Real.pi := Real.two_pi_pos
  have continuousF : ContinuousOn F (closedBall 0 1) :=
    P.continuous.comp_continuousOn (morrey_extension_continuous_closedDisk extension)
  have harmonicF : HarmonicOnNhd F (ball 0 1) := fun z hz =>
    (euclidean_morrey_extension_harmonic hu extension hz).comp_CLM P
  have continuousψ : Continuous ψ :=
    continuous_const.mul (continuousψ₀.comp (continuous_id.div_const _))
  have boundary : ∀ θ, F (circleMap 0 1 θ)=circleMap 0 1 (ψ θ) := by
    intro θ
    have scale : 2*Real.pi*(θ/(2*Real.pi))=θ := by field_simp
    have value := boundaryValue (θ/(2*Real.pi))
    rw [scale] at value
    change P (U (circleMap 0 1 θ))=circleMap 0 1 (2*Real.pi*ψ₀ (θ/(2*Real.pi)))
    rw [value,circle]
    exact (circle_map_add_circle_parameter (ψ₀ (θ/(2*Real.pi)))).symm
  have shift (θ : ℝ) : (θ+2*Real.pi)/(2*Real.pi)=θ/(2*Real.pi)+1 := by field_simp
  have orientation : (Monotone ψ ∧ ∀ θ, ψ (θ+2*Real.pi)=ψ θ+2*Real.pi) ∨
      (Antitone ψ ∧ ∀ θ, ψ (θ+2*Real.pi)=ψ θ-2*Real.pi) := by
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
  have rank : ∀ z∈ball (0:ℂ) 1, Injective (fderiv ℝ U z) := by
    intro z hz
    have full := harmonic_monotone_circle_full_rank continuousF harmonicF continuousψ
      orientation boundary hz
    have differentiable : DifferentiableAt ℝ U z :=
      (euclidean_morrey_extension_harmonic hu extension hz).1.differentiableAt (by norm_num)
    have chain : fderiv ℝ F z=P.comp (fderiv ℝ U z) :=
      (P.hasFDerivAt.comp z differentiable.hasFDerivAt).fderiv
    rw [chain,ContinuousLinearMap.coe_comp] at full
    exact Injective.of_comp full
  refine ⟨u,U,e,hu,extension,fun z => he z,rank,?_⟩
  have continuousU : Continuous (fun z : ball (0:ℂ) 1 => U z) :=
    (morrey_extension_continuous_closedDisk extension).comp_continuous continuous_subtype_val
      (fun z => ball_subset_closedBall z.2)
  apply IsEmbedding.of_comp continuousU P.continuous
  have equal : (P ∘ fun z : ball (0:ℂ) 1 => U z)=(Subtype.val ∘ e) := by
    funext z
    exact (he z).symm
  rw [equal]
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

/-- The same actual Morrey disk as a continuous section of the projection
over the whole open unit disk: an embedded graph with exactly the
interior image of the Morrey disk. -/
theorem euclidean_morrey_circle_projection_section
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (smoothEmbedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (circle : ∀ θ : loopCircle, P (γ θ)=(AddCircle.toCircle θ : ℂ)) :
    ∃ (u : C(closedDisk,EuclideanSpace ℝ (Fin 3))) (U : ℂ → EuclideanSpace ℝ (Fin 3)),
      IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u ∧
      SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U ∧
      (∀ z∈ball (0:ℂ) 1, Injective (fderiv ℝ U z)) ∧
      ∃ s : ball (0:ℂ) 1 → EuclideanSpace ℝ (Fin 3),
        IsEmbedding s ∧ (∀ w, P (s w)=w) ∧ range s=U '' ball (0:ℂ) 1 := by
  obtain ⟨u,U,e,hu,extension,he,rank,embedded⟩ :=
    euclidean_morrey_circle_projection_graph γ smoothEmbedded P circle
  refine ⟨u,U,hu,extension,rank,fun w => U (e.symm w),?_,?_,?_⟩
  · exact embedded.comp e.symm.isEmbedding
  · intro w
    rw [←he (e.symm w),e.apply_symm_apply]
  · ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨(e.symm w : ℂ),(e.symm w).2,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e ⟨z,hz⟩,by simp only [e.symm_apply_apply]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_circle_projection_graph
#print axioms TwoAxisHelicoid.euclidean_morrey_circle_projection_section
