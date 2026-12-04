import TwoAxisHelicoid.PaperSpinBranchCanonicalDifferential
import TwoAxisHelicoid.PaperInducedSpinExistence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology ContDiff Manifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Regular locus and union of disjoint divisor disks. The common multiplier
takes regular scalar coordinates to disk coordinates. -/
structure SpinDivisorOverlap (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  U : Set Y
  V : Set Y
  openU : IsOpen U
  openV : IsOpen V
  cover : ∀ x,x∈U ∨ x∈V
  t : Y→ℂ
  nonzero : ∀ x∈U∩V,t x≠0
  holomorphic : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω t (U∩V)

namespace SpinDivisorOverlap
variable (B : SpinDivisorOverlap Y)

def domain : Bool→Set Y
  | false=>B.U
  | true=>B.V

def multiplier : Bool→Bool→Y→ℂ
  | false,false=>fun _=>1
  | true,true=>fun _=>1
  | false,true=>B.t
  | true,false=>fun x=>(B.t x)⁻¹

theorem multiplier_cocycle (i j k : Bool) (x : Y)
    (hi : x∈B.domain i) (hj : x∈B.domain j) (hk : x∈B.domain k) :
    B.multiplier j k x*B.multiplier i j x=B.multiplier i k x := by
  cases i <;> cases j <;> cases k <;> simp only [domain] at * <;>
    simp only [multiplier,one_mul,mul_one]
  all_goals first | exact inv_mul_cancel₀ (B.nonzero x ⟨‹_›,‹_›⟩) | exact mul_inv_cancel₀ (B.nonzero x ⟨‹_›,‹_›⟩)

theorem multiplier_holomorphic (i j : Bool) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (B.multiplier i j) (B.domain i ∩ B.domain j) := by
  cases i <;> cases j
  · exact contMDiffOn_const
  · exact B.holomorphic
  · rw [inter_comm]
    exact B.holomorphic.inv₀ B.nonzero
  · exact contMDiffOn_const

def core : VectorBundleCore ℂ Y ℂ Bool where
  baseSet := B.domain
  isOpen_baseSet i := by cases i <;> first | exact B.openU | exact B.openV
  indexAt x := open Classical in if x∈B.U then false else true
  mem_baseSet_at x := by
    classical
    by_cases hx : x∈B.U
    · simpa only [ite_eq_left hx,domain] using hx
    · simpa only [ite_eq_right hx,domain] using (B.cover x).resolve_left hx
  coordChange i j x := B.multiplier i j x • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x _ v := by cases i <;> simp [multiplier]
  continuousOn_coordChange i j := (B.multiplier_holomorphic i j).continuousOn.smul continuousOn_const
  coordChange_comp i j k x hx v := by
    change B.multiplier j k x*(B.multiplier i j x*v)=B.multiplier i k x*v
    rw [←mul_assoc,B.multiplier_cocycle i j k x hx.1.1 hx.1.2 hx.2]

instance : B.core.IsContMDiff 𝓘(ℂ) ω where
  contMDiffOn_coordChange i j := (B.multiplier_holomorphic i j).smul contMDiffOn_const

abbrev Line := B.core.Fiber

instance originalRealScalar (x : Y) : Module ℝ (B.Line x) := inferInstanceAs (Module ℝ ℂ)
instance originalScalarTower (x : Y) : IsScalarTower ℝ ℂ (B.Line x) := inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
instance originalRealBundle : VectorBundle ℝ ℂ B.Line := complexVectorBundleRealGeneral ℂ B.Line
instance originalRealSmooth [IsManifold 𝓘(ℂ) ω Y] : ContMDiffVectorBundle ∞ ℂ B.Line 𝓘(ℝ,ℂ) :=
  complexAnalyticVectorBundleRealGeneral ℂ B.Line

/-- The actual coordinates in the atlas of the glued line are related by the
prescribed meromorphic multiplier. -/
theorem coordinate_relation (i j : Bool) {x : Y} (hi : x∈B.domain i) (hj : x∈B.domain j)
    (v : B.Line x) :
    (B.core.localTriv j ⟨x,v⟩).2 = B.multiplier i j x*(B.core.localTriv i ⟨x,v⟩).2 := by
  change B.core.coordChange (B.core.indexAt x) j x v =
    B.core.coordChange i j x (B.core.coordChange (B.core.indexAt x) i x v)
  exact (B.core.coordChange_comp (B.core.indexAt x) i j x ⟨⟨B.core.mem_baseSet_at x,hi⟩,hj⟩ v).symm

end SpinDivisorOverlap
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinDivisorOverlap.multiplier_cocycle
#print axioms TwoAxisHelicoid.Paper.SpinDivisorOverlap.originalRealSmooth
#print axioms TwoAxisHelicoid.Paper.SpinDivisorOverlap.coordinate_relation
