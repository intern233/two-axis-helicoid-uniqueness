import TwoAxisHelicoid.PaperSpinMorseSquareNeighborhood
import TwoAxisHelicoid.PaperSpinMorseBandExteriorProduct

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Manifold Complex
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinMorseSaddleDisk (u : ℂ→ℝ) (s r d : ℝ) : Set (ℂ × ℝ) :=
  {v | spinMorseCrossRadius v.1 < r ∧ |v.2|≤d ∧ s*(v.1.re^2-v.1.im^2) = u v.1*v.2}

def spinMorseBandInnerChart (f w : Y→ℝ) (weight : ℂ→ℝ) (h s d r R : ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞)
    (disk : c.target=ball 0 R) (small : 2*r<R)
    (quadratic : ∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2))
    (localWeight : ∀y∈c.source,w y=weight (c y)) :
    spinMorseOuterBand f w h d (spinMorseOpenSquare c r) ≃ₜ spinMorseSaddleDisk weight s r d where
  toFun v := ⟨(c v.1.1,v.1.2),v.2.1.2,v.2.2.1,by
    have eq := v.2.2.2
    rw [quadratic _ v.2.1.1,localWeight _ v.2.1.1] at eq
    exact add_left_cancel eq⟩
  invFun v := ⟨(c.symm v.1.1,v.1.2),by
    have inT : v.1.1 ∈ c.target := disk ▸ spinMorseSquare_into_disk small v.2.1.le
    have inS := c.map_target inT
    refine ⟨⟨inS,?_⟩,v.2.2.1,?_⟩
    · change spinMorseCrossRadius (c (c.symm v.1.1))<r
      rw [spinMorsePartial_right_inv c inT]
      exact v.2.1
    · change f (c.symm v.1.1)=h+w (c.symm v.1.1)*v.1.2
      let y := c.symm v.1.1
      have hcy : c y=v.1.1 := spinMorsePartial_right_inv c inT
      change f y=h+w y*v.1.2
      rw [quadratic y inS,localWeight y inS,hcy,v.2.2.2]⟩
  left_inv v := Subtype.ext (Prod.ext (c.left_inv v.2.1.1) rfl)
  right_inv v := Subtype.ext (Prod.ext (c.right_inv (disk ▸ spinMorseSquare_into_disk small v.2.1.le)) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
    apply continuous_iff_continuousAt.mpr
    intro v
    let g (b : spinMorseOuterBand f w h d (spinMorseOpenSquare c r)) := b.1.1
    have cg : Continuous g := continuous_fst.comp continuous_subtype_val
    have dc : ContinuousAt c (g v) := c.toOpenPartialHomeomorph.continuousAt v.2.1.1
    exact dc.comp cg.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
    apply continuous_iff_continuousAt.mpr
    intro v
    have hT : v.1.1∈c.target := disk ▸ spinMorseSquare_into_disk small v.2.1.le
    let g (b : spinMorseSaddleDisk weight s r d) := b.1.1
    have cg : Continuous g := continuous_fst.comp continuous_subtype_val
    have dc : ContinuousAt c.symm (g v) := c.symm.toOpenPartialHomeomorph.continuousAt hT
    exact dc.comp cg.continuousAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseBandInnerChart
