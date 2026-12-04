import TwoAxisHelicoid.PaperUnitSpinFrameAtPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Bundle
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The literal differential of the holomorphic coordinate is a holomorphic
section of the native cotangent bundle on the whole chart domain. -/
theorem spin_chart_differential_holomorphic (d:OpenPartialHomeomorph Y ℂ)
    (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {x:Y} (hx:x∈d.source) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ→L[ℂ]ℂ)) ω
      (fun y=>(⟨y,mfderiv 𝓘(ℂ) 𝓘(ℂ) d y⟩:SurfaceCotangentTotal (Y:=Y))) x := by
  let e:=trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x
  have tg := (contMDiffAt_of_mem_maximalAtlas hd hx).contMDiffAt_tangentMap
     (X:=(⟨x,e.symmL ℂ x 1⟩:TangentBundle 𝓘(ℂ) Y)) (by simp : ω+1≤ω)
  have v : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
    (fun y=>(⟨d y,mfderiv 𝓘(ℂ) 𝓘(ℂ) d y (e.symmL ℂ y 1)⟩:TangentBundle 𝓘(ℂ) ℂ)) x :=
    tg.comp x (tangent_trivialization_unit_section_holomorphic (Y:=Y) x)
  have sc:=(Bundle.contMDiffAt_totalSpace.mp v).2
  have rs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y=>mfderiv 𝓘(ℂ) 𝓘(ℂ) d y (e.symmL ℂ y 1)) x := by
    apply sc.congr_of_eventuallyEq
    filter_upwards [] with y
    exact congrArg Prod.snd (trivializationAt_model_space_apply (⟨d y,mfderiv 𝓘(ℂ) 𝓘(ℂ) d y (e.symmL ℂ y 1)⟩:TangentBundle 𝓘(ℂ) ℂ) (d x)).symm
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  apply (complexCovectorCoefficientEquiv.symm.contDiff.contMDiff.contMDiffAt.comp x rs).congr_of_eventuallyEq
  filter_upwards [] with y
  apply complexCovectorCoefficientEquiv.injective
  change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ y
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) d y (e.symmL ℂ y 1))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  exact (complexCovectorCoefficientEquiv.apply_symm_apply _).symm

variable (E:Y→Type*) [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y))

/-- A continuous square root of the chart differential is an actual holomorphic
spin frame, in the canonical complex structure of the given spin square. -/
theorem spin_unit_chart_section_holomorphic (A:SpinHolomorphicAtlas E μ)
    (d:OpenPartialHomeomorph Y ℂ) (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (s:∀ x,E x)
    (hc:ContinuousOn (fun x=>(⟨x,s x⟩:Bundle.TotalSpace ℂ E)) d.source)
    (one:∀ x∈d.source,μ ⟨x,s x⟩=⟨x,mfderiv 𝓘(ℂ) 𝓘(ℂ) d x⟩) {x:Y} (hx:x∈d.source) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y=>(⟨y,s y⟩:Bundle.TotalSpace ℂ E)) x := by
  let := A.fb
  let := A.vb
  let := A.ha
  apply (A.criterion s x ?_).mpr
  · apply (spin_chart_differential_holomorphic d hd hx).congr_of_eventuallyEq
    filter_upwards [d.open_source.mem_nhds hx] with y hy using one y hy
  · filter_upwards [d.open_source.mem_nhds hx] with y hy
    exact (hc y hy).continuousAt (d.open_source.mem_nhds hy)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_chart_differential_holomorphic
#print axioms TwoAxisHelicoid.Paper.spin_unit_chart_section_holomorphic
