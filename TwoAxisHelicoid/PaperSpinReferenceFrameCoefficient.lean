import TwoAxisHelicoid.PaperSpinCoordinateCoefficientUnit
import TwoAxisHelicoid.PaperQuadraticLocalFrames

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology Bundle
open scoped Topology ContDiff Manifold

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀ y,TopologicalSpace (E y)] [∀ y,AddCommGroup (E y)] [∀ y,Module ℂ (E y)]
  [TopologicalSpace (TotalSpace ℂ E)]
variable (μ:TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (A:SpinHolomorphicAtlas E μ)

/-- The coefficient of the square of the old unit frame, evaluated on the
actual inverse chart tangent, is analytic and nowhere zero wherever the
chart lies in the original bundle trivialization. -/
theorem spin_reference_frame_coefficient
    (base:∀ v,(μ v).1=v.1) (onto:Function.Surjective μ)
    (hom:∀ (y:Y) (c:ℂ) (v:E y),nativeSpinSquareFiber E μ y (c•v)=c^2 •nativeSpinSquareFiber E μ y v)
    (p:Y) (d:OpenPartialHomeomorph Y ℂ) (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) :
    letI := A.fb
    ∀ z∈d.target, d.symm z∈(trivializationAt ℂ E p).baseSet →
      let f := nativePunctureFormCoefficient (fun y=>nativeSpinSquareFiber E μ y (bundleUnitFrame E p y)) d
      AnalyticAt ℂ f z ∧ f z≠0 := by
  let := A.fb
  let := A.vb
  let := A.ha
  intro z hz htriv
  let x:=d.symm z
  let e:=trivializationAt ℂ E p
  let s:=bundleUnitFrame E p
  let f:=nativePunctureFormCoefficient (fun y=>nativeSpinSquareFiber E μ y (s y)) d
  change AnalyticAt ℂ f z ∧ f z≠0
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun u=>(⟨u,s u⟩:TotalSpace ℂ E)) y := by
    filter_upwards [e.open_baseSet.mem_nhds htriv] with y hy
    exact bundleUnitFrame_holomorphic E p y hy
  constructor
  · apply nativePunctureFormCoefficient_analyticAt _ d hd z hz
    have hμ := (A.criterion s x (hs.mono fun _ h=>h.continuousAt)).mp hs.self_of_nhds
    apply hμ.congr_of_eventuallyEq
    filter_upwards [] with y
    apply TotalSpace.ext
    · exact (base ⟨y,s y⟩).symm
    · rfl
  · let D:SurfaceCanonicalFiber x:=mfderiv 𝓘(ℂ) 𝓘(ℂ) d x
    obtain ⟨⟨y,v⟩,hv⟩:=onto ⟨x,D⟩
    have yx:y=x:=(base ⟨y,v⟩).symm.trans (congrArg TotalSpace.proj hv)
    subst y
    have hw : nativeSpinSquareFiber E μ x v=D:=
      congrArg (fun w:SurfaceCotangentTotal (Y:=Y)=>(show ℂ→L[ℂ]ℂ from w.2)) hv
    let L:=e.continuousLinearEquivAt ℂ x htriv
    have scalar:v=L v • s x := by
      apply L.injective
      rw [map_smul]
      change L v=L v*L (L.symm 1)
      rw [L.apply_symm_apply,mul_one]
    have unit : D (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))=1:=spin_chart_inverse_unit hd hz
    have mult:=hom x (L v) (s x)
    rw [←scalar,hw] at mult
    have res:=congrArg (fun K:ℂ→L[ℂ]ℂ=>K (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))) mult
    change D _ = (L v)^2*f z at res
    rw [unit] at res
    intro h
    simp [h] at res

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_reference_frame_coefficient
