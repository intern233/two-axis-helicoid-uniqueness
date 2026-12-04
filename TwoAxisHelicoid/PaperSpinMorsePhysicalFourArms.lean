import TwoAxisHelicoid.PaperSpinMorseBandInnerPatch

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Complex Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinMorseExteriorOverlap (c : PartialDiffeomorph Rp Rp Y ℂ ∞) (l r : ℝ) : Set Y :=
  spinMorseOpenSquare c r ∩ (spinMorseClosedSquare c l)ᶜ

def spinMorseCrossRead (f : Y→ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {h s l r R : ℝ}
    (disk : c.target=ball 0 R) (lr : l≤r) (rr : 2*r<R) (hn : s≠0)
    (quadratic : ∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2)) :
    spinMorseOuterLevel f h (spinMorseExteriorOverlap c l r) ≃ₜ spinMorseFourArmBand l r where
  toFun v := ⟨c v.1,by
    have hs : v.1∈c.source := v.2.1.1.1
    have q := quadratic v.1 hs
    rw [v.2.2] at q
    have zz : s*((c v.1).re^2-(c v.1).im^2)=0 := by linarith
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left hn)
    refine ⟨eq,lt_of_not_ge (fun hh=>?_ ),v.2.1.1.2⟩
    exact v.2.1.2 ((spinMorseClosedSquare_iff c disk (r:=l) (by linarith) v.1).mpr ⟨hs,hh⟩)⟩
  invFun v := ⟨c.symm v.1,by
    have ht : v.1∈c.target := disk ▸ spinMorseSquare_into_disk rr v.2.2.2.le
    let y := c.symm v.1
    have ys : y∈c.source := c.map_target ht
    have inv : c y=v.1 := spinMorsePartial_right_inv c ht
    change (y∈spinMorseOpenSquare c r ∩ (spinMorseClosedSquare c l)ᶜ) ∧ f y=h
    refine ⟨⟨⟨ys,?_⟩,?_⟩,?_⟩
    · change spinMorseCrossRadius (c y)<r
      rw [inv];exact v.2.2.2
    · intro hy
      have hh := ((spinMorseClosedSquare_iff c disk (r:=l) (by linarith) y).mp hy).2
      rw [inv] at hh
      exact not_le_of_gt v.2.2.1 hh
    · rw [quadratic y ys,inv,v.2.1,sub_self,mul_zero,add_zero]⟩
  left_inv v := Subtype.ext (c.left_inv v.2.1.1.1)
  right_inv v := Subtype.ext (spinMorsePartial_right_inv c (disk ▸ spinMorseSquare_into_disk rr v.2.2.2.le))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr (fun v=>(c.toOpenPartialHomeomorph.continuousAt v.2.1.1.1).comp continuous_subtype_val.continuousAt)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro v
    have ht : v.1∈c.target := disk ▸ spinMorseSquare_into_disk rr v.2.2.2.le
    exact (c.symm.toOpenPartialHomeomorph.continuousAt ht).comp continuous_subtype_val.continuousAt

def spinPhysicalFourStripProduct (f w : Y→ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {h s l r R d : ℝ}
    (disk : c.target=ball 0 R) (hl : 0≤l) (lr : l≤r) (rr : 2*r<R) (hn : s≠0)
    (quadratic : ∀y∈c.source,f y=h+s*((c y).re^2-(c y).im^2)) (off : ∀y∈spinMorseExteriorOverlap c l r,w y=0) :
    ((Bool × Bool) × Ioo l r) × Icc (-d) d ≃ₜ spinMorseOuterBand f w h d (spinMorseExteriorOverlap c l r) :=
  (((spinMorseFourArmHomeomorph l r hl).trans (spinMorseCrossRead f c disk lr rr hn quadratic).symm).prodCongr (Homeomorph.refl _)).trans
    (spinMorseOuterBandProduct f w h d _ off)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPhysicalFourStripProduct
