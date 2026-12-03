import TwoAxisHelicoid.PaperSpinCrossingReconnection
import Mathlib.Analysis.Convex.Contractible

/-! Local tangent charts for transverse arcs in any Riemann surface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (e : Trivialization ℂ (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ) Y → Y)) [e.IsLinear ℂ]

/-- The region in the punctured tangent bundle above a base subset where the tangent
vector expressed in a single trivialization belongs to the chosen cone. -/
def nonzeroTangentChartRegion (U : Set Y) (A : Set ℂ) : Set (SurfaceNonzeroTangent Y) :=
  {v | v.1.1∈U ∧ (e v.1).2∈A}

def nonzeroTangentChartRegionEquiv (U : Set Y) (A : Set ℂ)
    (hu : U⊆e.baseSet) (ha : (0:ℂ)∉A) : nonzeroTangentChartRegion e U A ≃ₜ U × A := by
  let f : nonzeroTangentChartRegion e U A → U × A := fun v =>
    (⟨v.1.1.1,v.2.1⟩,⟨(e v.1.1).2,v.2.2⟩)
  have hmem (x : U × A) : (e ⟨x.1.1,e.symm x.1.1 x.2.1⟩).2 = x.2.1 :=
    congrArg Prod.snd (e.apply_mk_symm (hu x.1.2) x.2.1)
  have nz (x : U × A) : e.symm x.1.1 x.2.1 ≠ 0 := by
    intro h
    have he := hmem x
    rw [h,e.apply_eq_prod_continuousLinearEquivAt ℂ x.1.1 (hu x.1.2),map_zero] at he
    change (0:ℂ)=x.2.1 at he
    exact ha (he.symm ▸ x.2.2)
  let g : U × A → nonzeroTangentChartRegion e U A := fun x =>
    ⟨⟨⟨x.1.1,e.symm x.1.1 x.2.1⟩,nz x⟩,x.1.2,(hmem x).symm ▸ x.2.2⟩
  have cf : Continuous f := by
    have cv : Continuous (fun v : nonzeroTangentChartRegion e U A => v.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have cy := (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℂ))).comp cv
    have ct := e.continuousOn.comp_continuous cv (fun v => e.mem_source.mpr (hu v.2.1))
    exact (cy.subtype_mk _).prodMk (ct.snd.subtype_mk _)
  have cg : Continuous g := by
    have cx : Continuous (fun q : U × A => (q.1.1,q.2.1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have cv := e.continuousOn_symm.comp_continuous cx (fun x => ⟨hu x.1.2,Set.mem_univ _⟩)
    exact (cv.subtype_mk _).subtype_mk _
  refine ⟨⟨f,g,?_,?_⟩,cf,cg⟩
  · intro x
    apply Subtype.ext; apply Subtype.ext
    change (⟨x.1.1.1,e.symm x.1.1.1 (e x.1.1).2⟩ : TangentBundle 𝓘(ℂ) Y) = x.1.1
    rw [e.symm_proj_apply x.1.1 (hu x.2.1)]
  · intro x
    exact Prod.ext rfl (Subtype.ext (hmem x))

theorem nonzeroTangentChartRegion_simplyConnected (U : Set Y) (A : Set ℂ)
    (hu : U⊆e.baseSet) [ContractibleSpace U] (ha : (0:ℂ)∉A) (conv : Convex ℝ A)
    (ne : A.Nonempty) : IsSimplyConnected (nonzeroTangentChartRegion e U A) := by
  let _ := conv.contractibleSpace ne
  exact (nonzeroTangentChartRegionEquiv e U A hu ha).toHomotopyEquiv.simplyConnectedSpace
end

/-- In plane coordinates this determinant is nonzero exactly for transverse oriented tangent
directions. -/
def crossingDeterminant (a b : ℂ) : ℝ := a.re*b.im-a.im*b.re

/-- The real functional assigning the value one to both given oriented transverse directions. -/
def crossingConeFunctional (a b : ℂ) : ℂ →L[ℝ] ℝ :=
  ((b.im-a.im)/crossingDeterminant a b) • Complex.reCLM + ((a.re-b.re)/crossingDeterminant a b) • Complex.imCLM

theorem crossingConeFunctional_left {a b : ℂ} (h : crossingDeterminant a b≠0) :
    crossingConeFunctional a b a=1 := by
  change ((b.im-a.im)/crossingDeterminant a b)*a.re + ((a.re-b.re)/crossingDeterminant a b)*a.im = 1
  field_simp [h]; unfold crossingDeterminant; ring

theorem crossingConeFunctional_right {a b : ℂ} (h : crossingDeterminant a b≠0) :
    crossingConeFunctional a b b=1 := by
  change ((b.im-a.im)/crossingDeterminant a b)*b.re + ((a.re-b.re)/crossingDeterminant a b)*b.im = 1
  field_simp [h]; unfold crossingDeterminant; ring

def crossingTangentCone (a b : ℂ) : Set ℂ := crossingConeFunctional a b ⁻¹' Ioi 0

theorem crossingTangentCone_open (a b : ℂ) : IsOpen (crossingTangentCone a b) :=
  isOpen_Ioi.preimage (crossingConeFunctional a b).continuous

theorem crossingTangentCone_convex (a b : ℂ) : Convex ℝ (crossingTangentCone a b) :=
  (convex_Ioi (0:ℝ)).linear_preimage (crossingConeFunctional a b).toLinearMap

theorem crossingTangentCone_missing_zero (a b : ℂ) : (0:ℂ)∉crossingTangentCone a b := by
  simp [crossingTangentCone]

theorem crossingTangentCone_directions {a b : ℂ} (h : crossingDeterminant a b≠0) :
    a∈crossingTangentCone a b ∧ b∈crossingTangentCone a b := by
  simp [crossingTangentCone,crossingConeFunctional_left h,crossingConeFunctional_right h]

theorem transverseTangentChart_simplyConnected {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y]
    (e : Trivialization ℂ (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ) Y → Y)) [e.IsLinear ℂ]
    (U : Set Y) (hu : U⊆e.baseSet) [ContractibleSpace U] {a b : ℂ}
    (transverse : crossingDeterminant a b≠0) :
    IsSimplyConnected (nonzeroTangentChartRegion e U (crossingTangentCone a b)) :=
  nonzeroTangentChartRegion_simplyConnected e U _ hu (crossingTangentCone_missing_zero a b)
    (crossingTangentCone_convex a b) ⟨a,(crossingTangentCone_directions transverse).1⟩

end TwoAxisHelicoid.Paper
