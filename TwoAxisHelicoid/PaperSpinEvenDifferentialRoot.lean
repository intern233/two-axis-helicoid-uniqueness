import TwoAxisHelicoid.PaperSpinChartCotangentDifferential

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]

/-- Genuine meromorphic differential with even divisor, specified by its
regular cotangent section and its exact local expansions in parameters. -/
structure SpinEvenDifferential (M : Finset Y) where
  c : M→OpenPartialHomeomorph Y ℂ
  chart : ∀ a,c a∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y
  center : ∀ a : M,(a:Y)∈(c a).source
  zero : ∀ a : M,c a (a:Y)=0
  k : M→ℤ
  u : M→ℂ→ℂ
  analytic : ∀ a,AnalyticAt ℂ (u a) 0
  nonzero : ∀ a,u a 0≠0
  α : ∀ x : Y,SurfaceCanonicalFiber x
  regular : ∀ x∉M,ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun y=>(⟨y,α y⟩ : SurfaceCotangentTotal (Y:=Y))) x
  unit : ∀ x∉M,(show ℂ →L[ℂ] ℂ from α x) 1≠0
  expansion : ∀ a : M,∀ᶠ x in 𝓝[≠] (a:Y),
    α x=((c a x)^k a)^2 • spinWeightedDifferential ((u a) ∘ (c a)) (c a) x

namespace SpinEvenDifferential
variable {M : Finset Y} (A : SpinEvenDifferential M)

def extendedForm (N : SpinDivisorNeighborhoods M A.c) (x : Y) : SurfaceCanonicalFiber x :=
  (N.patch x).elim 0 (fun a=>spinWeightedDifferential ((A.u a) ∘ A.c a) (A.c a) x)

theorem extendedForm_on (N : SpinDivisorNeighborhoods M A.c) (a : M) {x : Y} (hx : x∈N.sets a) :
    A.extendedForm N x=spinWeightedDifferential ((A.u a) ∘ A.c a) (A.c a) x := by
  simp [extendedForm,N.patch_eq a hx]

/-- Taking a square root of an even-divisor meromorphic one-form builds the
ordinary spin line with the exact prescribed local transition z^k. -/
theorem root_exists :
    ∃ N : SpinDivisorNeighborhoods M A.c,∃ K : SpinDivisorCanonicalForms (N.overlap A.k A.chart A.zero),
      K.form false=A.α ∧ K.form true=A.extendedForm N ∧
        IsSurfaceSpinSquare (N.overlap A.k A.chart A.zero).Line K.square := by
  let W := fun a : M=>{x : Y | AnalyticAt ℂ (A.u a) (A.c a x) ∧ A.u a (A.c a x)≠0 ∧
    (x≠(a:Y) → A.α x=((A.c a x)^A.k a)^2 • spinWeightedDifferential ((A.u a) ∘ A.c a) (A.c a) x)}
  have wnh (a : M) : W a∈𝓝 (a:Y) := by
    have t := (A.c a).continuousAt (A.center a)
    have au := (A.analytic a).eventually_analyticAt.and ((A.analytic a).continuousAt.eventually_ne (A.nonzero a))
    rw [←A.zero a] at au
    have first := t.eventually au
    have last := eventually_nhdsWithin_iff.mp (A.expansion a)
    filter_upwards [first,last] with y hy he
    exact ⟨hy.1,by simpa only [A.zero a] using hy.2,he⟩
  obtain ⟨N,good⟩ := spinDivisor_disjoint_neighborhoods M A.c W wnh A.center
  let B := N.overlap A.k A.chart A.zero
  let forms : Bool→∀ x : Y,SurfaceCanonicalFiber x := fun i=>if i then A.extendedForm N else A.α
  let K : SpinDivisorCanonicalForms B := {
    form := forms
    unit := by
      intro i x hx
      cases i
      · exact A.unit x hx
      · obtain ⟨a,h⟩ := mem_iUnion.mp hx
        change (show ℂ →L[ℂ] ℂ from A.extendedForm N x) 1≠0
        rw [A.extendedForm_on N a h]
        exact spinCoordinateDifferential_unit (A.chart a) (N.contained a h) (good a h).2.1
    holomorphic := by
      intro i x hx
      cases i
      · exact (A.regular x hx).contMDiffWithinAt
      · obtain ⟨a,h⟩ := mem_iUnion.mp hx
        have ch := contMDiffAt_of_mem_maximalAtlas (A.chart a) (N.contained a h)
        have us := (good a h).1.contDiffAt.contMDiffAt.comp x ch
        apply ContMDiffAt.contMDiffWithinAt
        apply (spinWeightedDifferential_holomorphic us ch).congr_of_eventuallyEq
        filter_upwards [(N.opens a).mem_nhds h] with y hy
        exact congrArg (fun v=>(⟨y,v⟩ : SurfaceCotangentTotal (Y:=Y))) (A.extendedForm_on N a hy)
    overlap := by
      intro x hx
      obtain ⟨a,h⟩ := mem_iUnion.mp hx.2
      change A.α x=(N.localValue 1 (fun j y=>(A.c j y)^(A.k j)) x)^2 • A.extendedForm N x
      rw [N.localValue_on _ _ a h,A.extendedForm_on N a h]
      exact (good a h).2.2 (fun he=>hx.1 (he ▸ a.property)) }
  exact ⟨N,K,rfl,rfl,K.original_square⟩

end SpinEvenDifferential
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinEvenDifferential.extendedForm_on
#print axioms TwoAxisHelicoid.Paper.SpinEvenDifferential.root_exists
