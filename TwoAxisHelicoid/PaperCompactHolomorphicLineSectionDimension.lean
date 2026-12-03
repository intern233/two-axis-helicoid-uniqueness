import TwoAxisHelicoid.PaperHolomorphicLineDivisorRigidity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite dimensionality of the genuine H⁰ of any holomorphic line bundle on a compact
connected Riemann surface, using the divisor of a nonzero section. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

/-- Taylor coefficient before factorial normalization in the preferred base chart and line frame. -/
def holomorphicLineSectionJet (p : Y) (i : ℕ) : ContMDiffSection 𝓘(ℂ) ℂ ω E →ₗ[ℂ] ℂ := by
  let e := trivializationAt ℂ E p
  let c := chartAt ℂ p
  have ps : p∈c.source := mem_chart_source ℂ p
  have pe : p∈e.baseSet := mem_baseSet_trivializationAt ℂ E p
  have near : ∀ᶠ z in 𝓝 (c p),c.symm z∈e.baseSet := by
    apply (c.symm.continuousAt (c.map_source ps)).eventually
    rw [c.left_inv ps]
    exact e.open_baseSet.mem_nhds pe
  refine { toFun := fun S=>iteratedDeriv i (bundleSectionLocalCoefficient E S p p) (c p)
           map_add' := ?_
           map_smul' := ?_ }
  · intro S T
    have eq : bundleSectionLocalCoefficient E (S+T) p p =ᶠ[𝓝 (c p)]
        bundleSectionLocalCoefficient E S p p + bundleSectionLocalCoefficient E T p p := by
      filter_upwards [near] with z bz
      exact (e.linear ℂ bz).map_add (S _) (T _)
    exact ((eq.iteratedDeriv i).self_of_nhds).trans (iteratedDeriv_add
      (holomorphicSectionCoefficient_self E S p).contDiffAt (holomorphicSectionCoefficient_self E T p).contDiffAt)
  · intro a S
    have eq : bundleSectionLocalCoefficient E (a • S) p p =ᶠ[𝓝 (c p)]
        a • bundleSectionLocalCoefficient E S p p := by
      filter_upwards [near] with z bz
      exact (e.linear ℂ bz).map_smul a (S _)
    exact ((eq.iteratedDeriv i).self_of_nhds).trans (iteratedDeriv_const_smul_field a _)

theorem compactHolomorphicLineSection_finite [CompactSpace Y] [PreconnectedSpace Y] :
    Module.Finite ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E) := by
  classical
  let H := ContMDiffSection 𝓘(ℂ) ℂ ω E
  by_cases nonzero : ∃ S : H,S≠0
  swap
  · push Not at nonzero
    exact Module.Finite.of_injective (0 : H →ₗ[ℂ] ℂ) (fun x y _=>(nonzero x).trans (nonzero y).symm)
  obtain ⟨S,hs⟩ := nonzero
  obtain ⟨a,ha⟩ : ∃ a : Y,S a≠0 := by
    by_contra! all
    exact hs (ContMDiffSection.ext (fun p=>all p))
  let Z := {p : Y | S p=0}
  have FZ : Z.Finite := holomorphicLineSection_finite_zeros E S hs
  let _ := FZ.fintype
  let m := fun p : Y=>analyticOrderNatAt (bundleSectionLocalCoefficient E S p p) (chartAt ℂ p p)
  let record : H →ₗ[ℂ] ℂ × ((p : Z) → Fin (m p.1) → ℂ) :=
    (holomorphicLineSectionJet E a 0).prod (LinearMap.pi (fun p : Z=>LinearMap.pi (fun i : Fin (m p.1)=>
      holomorphicLineSectionJet E p.1 i.1)))
  apply Module.Finite.of_injective record
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro T ht
  have anc : (holomorphicLineSectionJet E a 0) T=0 := congrArg Prod.fst ht
  have j (p : Y) (i : ℕ) (hi : i<m p) :
      iteratedDeriv i (bundleSectionLocalCoefficient E T p p) (chartAt ℂ p p)=0 := by
    have zp : S p=0 := by
      apply (bundleSectionLocalCoefficient_zero_iff E S p p p (mem_chart_source ℂ p)
        (mem_baseSet_trivializationAt ℂ E p)).mp
      exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) hi))
    exact congrArg (fun v : ℂ × ((p : Z) → Fin (m p.1) → ℂ)=>v.2 ⟨p,zp⟩ ⟨i,hi⟩) ht
  obtain ⟨r,eq⟩ := holomorphicLineSection_scalar_of_dominated_divisor E S T hs j
  have zT : T a=0 := by
    apply (bundleSectionLocalCoefficient_zero_iff E T a a a (mem_chart_source ℂ a)
      (mem_baseSet_trivializationAt ℂ E a)).mp
    simpa only [holomorphicLineSectionJet,LinearMap.coe_mk,AddHom.coe_mk,iteratedDeriv_zero] using anc
  have eqa : r • S a=0 := (congrArg (fun t : H=>t a) eq).symm.trans zT
  have zr : r=0 := (smul_eq_zero.mp eqa).resolve_right ha
  simpa [zr] using eq

end TwoAxisHelicoid.Paper
