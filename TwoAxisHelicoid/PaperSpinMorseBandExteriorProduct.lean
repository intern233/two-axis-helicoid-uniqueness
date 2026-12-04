import TwoAxisHelicoid.PaperSpinCriticalBandLocalization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

variable {Y : Type} [TopologicalSpace Y]

def spinMorseOuterLevel (f : Y→ℝ) (h : ℝ) (U : Set Y) : Set Y := {y | y∈U ∧ f y=h}
def spinMorseOuterBand (f w : Y→ℝ) (h d : ℝ) (U : Set Y) : Set (Y × ℝ) :=
  {v | v.1∈U ∧ v∈spinLocalizedMorseBand f w h d}

def spinMorseOuterBandProduct (f w : Y→ℝ) (h d : ℝ) (U : Set Y) (zero : ∀x∈U,w x=0) :
    (spinMorseOuterLevel f h U) × Icc (-d) d ≃ₜ spinMorseOuterBand f w h d U where
  toFun v := ⟨(v.1.1,v.2.1),v.1.2.1,abs_le.mpr v.2.2,by
    change f v.1.1 = h+w v.1.1*v.2.1
    rw [zero _ v.1.2.1,zero_mul,add_zero,v.1.2.2]⟩
  invFun u := (⟨u.1.1,u.2.1,by simpa only [zero _ u.2.1,zero_mul,add_zero] using u.2.2.2⟩,
    ⟨u.1.2,abs_le.mp u.2.2.1⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseOuterBandProduct
