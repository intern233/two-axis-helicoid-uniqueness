import TwoAxisHelicoid.PaperHyperellipticSpinRoot
import TwoAxisHelicoid.PaperActualCompactSpinSectionDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

namespace SpinDivisorOverlap
omit [IsManifold 𝓘(ℂ) ω Y]
variable (B : SpinDivisorOverlap Y)

def readSection (i : Bool) : (∀ x,B.Line x) →ₗ[ℂ] (Y→ℂ) where
  toFun s x := (B.core.localTriv i ⟨x,s x⟩).2
  map_add' _ _ := funext fun x=>(B.core.coordChange _ _ x).map_add _ _
  map_smul' c _ := funext fun x=>(B.core.coordChange _ _ x).map_smul c _

theorem readSection_holomorphic_iff (i : Bool) {x : Y} (hx : x∈B.domain i) (s : ∀ x,B.Line x) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun z=>(⟨z,s z⟩ : TotalSpace ℂ B.Line)) x ↔
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (B.readSection i s) x := by
  let : MemTrivializationAtlas (B.core.localTriv i) := ⟨⟨i,rfl⟩⟩
  exact (B.core.localTriv i).contMDiffAt_section_iff hx

theorem readSection_injectiveAt (i : Bool) {x : Y} (hx : x∈B.domain i) (s t : ∀ z,B.Line z)
    (eq : B.readSection i s x=B.readSection i t x) : s x=t x :=
  ((B.core.localTriv i).linearEquivAt ℂ x hx).injective eq

/-- Reconstruction uses the preferred index at each base point and agrees
with both holomorphic trivializations on their open domains. -/
def glueSection (r v : Y→ℂ) (x : Y) : B.Line x := open Classical in if x∈B.U then r x else v x

theorem glueSection_coordinates (r v : Y→ℂ) (eq : ∀ x∈B.U∩B.V,v x=B.t x*r x) :
    (∀ x∈B.U,B.readSection false (B.glueSection r v) x=r x) ∧
    (∀ x∈B.V,B.readSection true (B.glueSection r v) x=v x) := by
  classical
  constructor
  · intro x h
    change B.multiplier (if x∈B.U then false else true) false x * (if x∈B.U then r x else v x)=r x
    simp [h,multiplier]
  · intro x h
    change B.multiplier (if x∈B.U then false else true) true x * (if x∈B.U then r x else v x)=v x
    by_cases hu : x∈B.U
    · exact (by simpa [hu,multiplier] using (eq x ⟨hu,h⟩).symm)
    · simp [hu,multiplier]

end SpinDivisorOverlap

namespace SpinDivisorCanonicalForms
variable {B : SpinDivisorOverlap Y} (K : SpinDivisorCanonicalForms B)

/-- For this originally constructed spin map, the canonical paper H⁰ is
exactly the genuine holomorphic sections in its actual gluing atlas. -/
theorem originalH0_iff (s : ∀ x,B.Line x) :
    s∈surfaceOriginalSpinH0 B.Line K.square K.original_square ↔
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun z=>(⟨z,s z⟩ : TotalSpace ℂ B.Line)) := by
  rw [surfaceOriginalSpinH0_mem]
  constructor
  · rintro ⟨ct,st⟩ x
    have surj (b : Y) : Function.Surjective (K.squareFiber b) := by
      intro ξ
      obtain ⟨⟨a,v⟩,eq⟩ := K.original_square.2.2.1 (⟨b,ξ⟩ : SurfaceCotangentTotal (Y:=Y))
      have h : a=b := congrArg (fun y : SurfaceCotangentTotal (Y:=Y)=>y.1) eq
      subst a
      exact ⟨v,TotalSpace.mk_inj.mp eq⟩
    exact (surface_spin_section_holomorphic_iff_square B.Line K.squareFiber K.square_holomorphic
      K.original_square.2.1 surj s x (Eventually.of_forall fun _=>ct.continuousAt)).mpr (st x)
  · intro hol
    exact ⟨hol.continuous,K.square_holomorphic.comp hol⟩

end SpinDivisorCanonicalForms
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinDivisorOverlap.readSection_holomorphic_iff
#print axioms TwoAxisHelicoid.Paper.SpinDivisorOverlap.glueSection_coordinates
#print axioms TwoAxisHelicoid.Paper.SpinDivisorCanonicalForms.originalH0_iff
