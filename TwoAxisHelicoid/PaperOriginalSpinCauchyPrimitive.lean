import TwoAxisHelicoid.PaperOriginalSpinDbarSmoothing

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff Convolution

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

omit [T2Space Y] [CompactSpace Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarWeightedSource_eq_input (i : P.points) (f : spinDbarBanachSections P) (w : ↥(spinDbarPlaneSource P i)) :
    spinDbarWeightedSource P i f w.val = spinDbarColumnInput P i f w := by
  let c := chartAt ℂ i.val
  let x := spinDbarPlaneSourcePoint P i w
  have hy := P.inside i x.property
  have ht : w.val ∈ c.target := by
    obtain ⟨y,h,eq⟩ := w.property
    exact eq ▸ c.map_source (P.inside i h).1
  have eq : c x.val=w.val := c.right_inv ht
  have h := spinDbarWeightedSource_chart P i f x.val hy
  rw [spinDbarRead_eq P f i.val x.val hy i x.property,spinDbarCoefficientTransition_self E i.val x.val hy,one_mul] at h
  exact ((congrArg (spinDbarWeightedSource P i f) eq.symm).trans h)

omit [T2Space Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarWeightedSource_transform (i : P.points) (f : spinDbarBanachSections P) (z : ℂ) :
    spinCauchyTransform (spinDbarWeightedSource P i f) z =
      (Real.pi:ℂ)⁻¹ * ∫ w : ↥(spinDbarPlaneSource P i),(z-w.val)⁻¹*spinDbarColumnInput P i f w ∂(spinDbarPlaneMeasure P i) := by
  let K := spinDbarPlaneSource P i
  let F := spinDbarWeightedSource P i f
  have Kc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have supp := spinDbarWeightedSource_support P i f
  unfold spinCauchyTransform
  rw [convolution_eq_swap]
  congr 1
  change (∫ w : ℂ,(z-w)⁻¹*F w)=(∫ w : K,(z-w.val)⁻¹*spinDbarColumnInput P i f w ∂(volume.comap ((↑) : K → ℂ)))
  have eq : (fun w : K=>(z-w.val)⁻¹*spinDbarColumnInput P i f w) = fun w : K=>(z-w.val)⁻¹*F w.val :=
    funext (fun w=>congrArg (fun a : ℂ=>(z-w.val)⁻¹*a) (spinDbarWeightedSource_eq_input P i f w).symm)
  rw [eq,integral_subtype_comap Kc.measurableSet (fun w=>(z-w)⁻¹*F w)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact mul_eq_zero_of_right _ (Function.notMem_support.mp (fun h=>hx (supp h)))

def spinDbarPatchPrimitive (i : P.points) (f : spinDbarBanachSections P) (z : ℂ) : ℂ :=
  P.cutoff i z * spinCauchyTransform (spinDbarWeightedSource P i f) z

omit [T2Space Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarPatchPrimitive_smooth (i : P.points) (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P) :
    ContDiff ℝ ∞ (spinDbarPatchPrimitive P i f) :=
  (P.cutoff_smooth i).mul (spinCauchyTransform_contDiff _ (spinDbarWeightedSource_smooth P i f sf)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_iff_compactSpace.mpr (spinDbarPlaneSource_compact P i)) (spinDbarWeightedSource_support P i f)))

omit [T2Space Y] [CompactSpace Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [IsManifold 𝓘(ℂ) ω Y]
  [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarPatchPrimitive_support (i : P.points) (f : spinDbarBanachSections P) :
    Function.support (spinDbarPatchPrimitive P i f) ⊆ tsupport (P.cutoff i) := by
  intro x hx
  apply subset_closure
  exact fun zero=>hx (by simp [spinDbarPatchPrimitive,zero])

omit [T2Space Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarPatchPrimitive_dbar (i : P.points) (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P) (z : ℂ) :
    spinDbar (spinDbarPatchPrimitive P i f) z = spinDbarWeightedSource P i f z + spinDbarColumnPlaneError P i f z := by
  let F := spinDbarWeightedSource P i f
  have hc := P.cutoff_smooth i
  have smooth : ContDiff ℝ 1 F := (spinDbarWeightedSource_smooth P i f sf).of_le (by simp)
  have supp := spinDbarWeightedSource_support P i f
  have comp : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    (isCompact_iff_compactSpace.mpr (spinDbarPlaneSource_compact P i)) supp
  have ct := (spinCauchyTransform_contDiff F smooth comp).differentiable one_ne_zero z
  have fixed : P.cutoff i z*F z=F z := by
    by_cases h : F z=0
    · simp [h]
    · rw [(P.cutoff_one i z (supp h)).self_of_nhds,one_mul]
  change spinDbar (fun w=>P.cutoff i w*spinCauchyTransform F w) z=_
  rw [spinDbar_product (hc.differentiable (by simp) z) ct,spinCauchyTransform_right_inverse F smooth comp,fixed,mul_comm (spinCauchyTransform F z)]
  exact congrArg (fun x : ℂ=>F z+spinDbar (P.cutoff i) z*x) (spinDbarWeightedSource_transform P i f z)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarWeightedSource_transform
#print axioms TwoAxisHelicoid.Paper.spinDbarPatchPrimitive_dbar
