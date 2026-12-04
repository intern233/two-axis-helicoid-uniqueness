import TwoAxisHelicoid.PaperSpinTwoChartDivisorLine

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Local nowhere-zero holomorphic one-forms after clearing the even
canonical divisor. Their transition records the square of the line
transition as an equality of genuine covectors. -/
structure SpinDivisorCanonicalForms (B : SpinDivisorOverlap Y) where
  form : Bool → ∀ x : Y,SurfaceCanonicalFiber x
  unit : ∀ i x,x∈B.domain i → (show ℂ →L[ℂ] ℂ from form i x) 1≠0
  holomorphic : ∀ i,ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun x=>(⟨x,form i x⟩ : SurfaceCotangentTotal (Y:=Y))) (B.domain i)
  overlap : ∀ x∈B.U∩B.V,form false x=(B.t x)^2 • form true x

namespace SpinDivisorCanonicalForms
variable {B : SpinDivisorOverlap Y} (K : SpinDivisorCanonicalForms B)

theorem compatibility (i j : Bool) (x : Y) (hi : x∈B.domain i) (hj : x∈B.domain j) :
    K.form i x=(B.multiplier i j x)^2 • K.form j x := by
  cases i <;> cases j
  · simp [SpinDivisorOverlap.multiplier]
  · exact K.overlap x ⟨hi,hj⟩
  · change K.form true x=(B.t x)⁻¹^2 • K.form false x
    rw [K.overlap x ⟨hj,hi⟩,smul_smul,←mul_pow,inv_mul_cancel₀ (B.nonzero x ⟨hj,hi⟩),one_pow,one_smul]
  · simp [SpinDivisorOverlap.multiplier]

def squareFiber (x : Y) (v : B.Line x) : SurfaceCanonicalFiber x :=
  (show ℂ from v)^2 • K.form (B.core.indexAt x) x

def square (v : TotalSpace ℂ B.Line) : SurfaceCotangentTotal (Y:=Y) := ⟨v.1,K.squareFiber v.1 v.2⟩

theorem in_coordinates (i : Bool) (x : Y) (hx : x∈B.domain i) (v : B.Line x) :
    K.squareFiber x v=((B.core.localTriv i ⟨x,v⟩).2)^2 • K.form i x := by
  rw [squareFiber,K.compatibility (B.core.indexAt x) i x (B.core.mem_baseSet_at x) hx,smul_smul]
  change ((show ℂ from v)^2*B.multiplier (B.core.indexAt x) i x ^2) • K.form i x =
    (B.multiplier (B.core.indexAt x) i x*(show ℂ from v))^2 • K.form i x
  rw [mul_pow,mul_comm]

theorem square_holomorphic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω K.square := by
  intro v
  let i := B.core.indexAt v.1
  have hi : v.1∈B.domain i := B.core.mem_baseSet_at v.1
  let e := trivializationAt (ℂ →L[ℂ] ℂ) (fun x : Y=>TangentSpace 𝓘(ℂ) x →L[ℂ] Bundle.Trivial Y ℂ x) v.1
  have he : v.1∈e.baseSet := mem_baseSet_trivializationAt _ _ _
  have ho := B.core.isOpen_baseSet i
  have p : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun a : TotalSpace ℂ B.Line=>a.1) v :=
    (Bundle.contMDiff_proj _).contMDiffAt
  let : MemTrivializationAtlas (B.core.localTriv i) := ⟨⟨i,rfl⟩⟩
  have coord : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun a : TotalSpace ℂ B.Line=>(B.core.localTriv i a).2) v :=
    (((B.core.localTriv i).contMDiffAt_iff (f:=id) (x₀:=v) ((B.core.localTriv i).mem_source.mpr hi)).mp contMDiffAt_id).2
  have form := ((e.contMDiffAt_iff (e.mem_source.mpr he)).mp
    (((K.holomorphic i) v.1 hi).contMDiffAt (ho.mem_nhds hi))).2
  apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
  refine ⟨p,?_⟩
  apply ((coord.pow 2).smul (form.comp v p)).congr_of_eventuallyEq
  filter_upwards [p.continuousAt.eventually (ho.mem_nhds hi),
    p.continuousAt.eventually (e.open_baseSet.mem_nhds he)] with a ha ae
  change (e ⟨a.1,K.squareFiber a.1 a.2⟩).2=
    (B.core.localTriv i a).2^2 • (e ⟨a.1,K.form i a.1⟩).2
  rw [K.in_coordinates i a.1 ha]
  exact (e.linearEquivAt ℂ a.1 ae).map_smul _ _

theorem original_square : IsSurfaceSpinSquare B.Line K.square := by
  refine ⟨fun _=>rfl,?_,?_,complex_contMDiff_bundle_real (K.square_holomorphic.of_le le_top)⟩
  · intro x a v
    change (a*(show ℂ from v))^2 • K.form _ x = a^2 • ((show ℂ from v)^2 • K.form _ x)
    rw [smul_smul,mul_pow]
  · rintro ⟨x,η⟩
    let i := B.core.indexAt x
    have nz := K.unit i x (B.core.mem_baseSet_at x)
    let c := Complex.sqrt ((show ℂ →L[ℂ] ℂ from η) 1/(show ℂ →L[ℂ] ℂ from K.form i x) 1)
    refine ⟨⟨x,(show B.Line x from c)⟩,?_⟩
    change (⟨x,K.squareFiber x c⟩ : SurfaceCotangentTotal (Y:=Y))=⟨x,η⟩
    congr 1
    apply complex_covector_eq_of_unit
    change c^2*(show ℂ →L[ℂ] ℂ from K.form i x) 1=(show ℂ →L[ℂ] ℂ from η) 1
    rw [show c^2=(show ℂ →L[ℂ] ℂ from η) 1/(show ℂ →L[ℂ] ℂ from K.form i x) 1 from complex_sqrt_square _]
    exact div_mul_cancel₀ _ nz

end SpinDivisorCanonicalForms
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinDivisorCanonicalForms.in_coordinates
#print axioms TwoAxisHelicoid.Paper.SpinDivisorCanonicalForms.square_holomorphic
#print axioms TwoAxisHelicoid.Paper.SpinDivisorCanonicalForms.original_square
