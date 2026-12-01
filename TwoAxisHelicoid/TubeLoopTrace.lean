import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.SmoothExtension
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenSubtype
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype
import TwoAxisHelicoid.DiskMoebiusCircleLift

/-!
Smooth disks in an open subset of Euclidean space with smooth embedded trace.

A smooth map `Φ` of the plane sending the closed unit disk into an open set
`U`, injective and immersed along the unit circle, restricts to a disk in
`U` with a smooth extension, and its trace is a smooth embedded loop in `U`:
smoothness and the immersion condition are read through the inclusion
(`contMDiff_subtypeVal_comp_iff`, `mfderiv_subtypeVal_comp`,
`mfderiv_eq_fderiv`) from the chain rule along `t ↦ e^{2πit}`
(`circle_map_add_circle_parameter`), and injectivity on the compact circle
gives a closed embedding.

Reuses the vendored open-subtype manifold lemmas, `SmoothDiskExtension`,
`IsSmoothEmbeddedLoop`, `diskTrace` and `circle_map_add_circle_parameter`
(DiskMoebiusCircleLift).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Metric Topology Complex
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The trace of a disk given by a map of the plane, along the standard
circle parameter. -/
theorem tube_trace_circleMap {U : TopologicalSpace.Opens 𝔼} {Φ : ℂ → 𝔼} {v : C(closedDisk,U)}
    (value : ∀ z : closedDisk,(v z : 𝔼)=Φ z) (t : ℝ) :
    (diskTrace v (t:loopCircle) : 𝔼)=Φ (circleMap 0 1 (2*Real.pi*t)) := by
  rw [circle_map_add_circle_parameter t]
  exact value (diskBoundary (t:loopCircle))

/-- A smooth map of the plane, sending the closed disk into `U` and injective
and immersed along the unit circle, gives a disk in `U` with a smooth
extension whose trace is a smooth embedded loop. -/
theorem tube_disk_trace_loop {U : TopologicalSpace.Opens 𝔼} {Φ : ℂ → 𝔼} (smooth : ContDiff ℝ ∞ Φ)
    (inside : ∀ z∈closedBall (0:ℂ) 1,Φ z∈U) (injective : InjOn Φ (sphere (0:ℂ) 1))
    (immersed : ∀ w∈sphere (0:ℂ) 1,fderiv ℝ Φ w (w*I)≠0) :
    ∃ (v : C(closedDisk,U)) (V : ℂ → U),SmoothDiskExtension (E := 𝔼) v V ∧
      (∀ z : closedDisk,(v z : 𝔼)=Φ z) ∧ IsSmoothEmbeddedLoop (E := 𝔼) (diskTrace v) := by
  classical
  have h0 : Φ 0∈U := inside 0 (by simp)
  let V : ℂ → U := fun z => if h : Φ z∈U then ⟨Φ z,h⟩ else ⟨Φ 0,h0⟩
  have Vval : ∀ z,Φ z∈U → (V z : 𝔼)=Φ z := fun z h => by simp [V,h]
  let N : Set ℂ := Φ ⁻¹' (U : Set 𝔼)
  have Nopen : IsOpen N := U.isOpen.preimage smooth.continuous
  have Nsub : closedBall (0:ℂ) 1⊆N := fun z hz => inside z hz
  have Vsmooth : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) ∞ V N := by
    rw [← DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff U V N]
    exact smooth.contMDiff.contMDiffOn.congr fun z hz => Vval z hz
  let v : C(closedDisk,U) := ⟨fun z => V z,
    Vsmooth.continuousOn.comp_continuous continuous_subtype_val fun z => Nsub z.2⟩
  have value : ∀ z : closedDisk,(v z : 𝔼)=Φ z := fun z => Vval z (inside z z.2)
  refine ⟨v,V,⟨fun _ => rfl,N,Nopen,Nsub,Vsmooth⟩,value,?_⟩
  have trace := tube_trace_circleMap value
  have onCircle : ∀ t : ℝ,circleMap 0 1 (2*Real.pi*t)∈sphere (0:ℂ) 1 := fun t => by
    simp [norm_circleMap_zero]
  have funEq : (fun s : ℝ => (diskTrace v (s:loopCircle) : 𝔼))=
      fun s => Φ (circleMap 0 1 (2*Real.pi*s)) := funext trace
  refine ⟨?_,?_,?_⟩
  · rw [← DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff U]
    have : (Subtype.val ∘ fun t : ℝ => diskTrace v (t:loopCircle))=
        fun t => Φ (circleMap 0 1 (2*Real.pi*t)) := funEq
    rw [this]
    exact (smooth.comp ((contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id))).contMDiff
  · apply (Continuous.isClosedEmbedding (diskTrace v).continuous ?_).isEmbedding
    intro θ₁ θ₂ h
    have h' : Φ (diskBoundary θ₁ : ℂ)=Φ (diskBoundary θ₂ : ℂ) := by
      rw [← value,← value]
      exact congrArg Subtype.val h
    have onB : ∀ θ,(diskBoundary θ : ℂ)∈sphere (0:ℂ) 1 := fun θ => by
      simp [diskBoundary]
    have eqB := injective (onB θ₁) (onB θ₂) h'
    exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective
      (show (AddCircle.toCircle θ₁ : ℂ)=AddCircle.toCircle θ₂ from eqB))
  · intro t h
    have e1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => (diskTrace v (s:loopCircle) : 𝔼)) t=
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => diskTrace v (s:loopCircle)) t :=
      DifferentialGeometry.mfderiv_subtypeVal_comp (fun s : ℝ => diskTrace v (s:loopCircle)) t
    have e2 : fderiv ℝ (fun s : ℝ => (diskTrace v (s:loopCircle) : 𝔼)) t 1=
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => (diskTrace v (s:loopCircle) : 𝔼)) t 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    have h1 : fderiv ℝ (fun s : ℝ => (diskTrace v (s:loopCircle) : 𝔼)) t 1=0 := by
      rw [e2,e1]
      exact h
    rw [funEq] at h1
    have hc : HasDerivAt (fun s : ℝ => circleMap 0 1 (2*Real.pi*s))
        ((2*Real.pi*1)•(circleMap 0 1 (2*Real.pi*t)*I)) t :=
      HasDerivAt.scomp t (hasDerivAt_circleMap 0 1 (2*Real.pi*t))
        ((hasDerivAt_id t).const_mul (2*Real.pi))
    have hΦ : HasDerivAt (fun s : ℝ => Φ (circleMap 0 1 (2*Real.pi*s)))
        (fderiv ℝ Φ (circleMap 0 1 (2*Real.pi*t))
          ((2*Real.pi*1)•(circleMap 0 1 (2*Real.pi*t)*I))) t :=
      (smooth.differentiable (by simp) (circleMap 0 1 (2*Real.pi*t))).hasFDerivAt.comp_hasDerivAt t hc
    rw [fderiv_apply_one_eq_deriv,hΦ.deriv,map_smul] at h1
    exact smul_ne_zero (by positivity) (immersed _ (onCircle t)) h1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_trace_circleMap
#print axioms TwoAxisHelicoid.tube_disk_trace_loop
