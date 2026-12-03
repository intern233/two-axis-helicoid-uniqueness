module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace TwoAxisHelicoid
open Complex Set Topology

/-- An oriented boundary point. The parameter of a horizontal cap
increases from the positive imaginary side to the negative one. -/
@[expose] def SignedSquareBoundary (q : unitInterval × unitInterval) (z : ℂ) : Prop :=
  (q.2=0 ∧ z.re<0) ∨ (q.2=1 ∧ 0<z.re) ∨ (q.1=0 ∧ 0<z.im) ∨ (q.1=1 ∧ z.im<0)

/-- Radially project any closed path avoiding zero to the square.
Every projected point comes with the strict sign of its corresponding
Cartesian component on the original curve. -/
theorem signed_square_boundary_path (z : C(unitInterval,ℂ)) (non : ∀ s, z s≠0) (closed : z 1=z 0) :
    ∃ e : C(unitInterval,unitInterval × unitInterval), e 1=e 0 ∧
      ∀ s, SignedSquareBoundary (e s) (z s) := by
  let d (s : unitInterval) := max |(z s).re| |(z s).im|
  have dp (s : unitInterval) : 0<d s := by
    by_contra! h
    apply non s
    have b := max_le_iff.mp h
    exact Complex.ext (abs_nonpos_iff.mp b.1) (abs_nonpos_iff.mp b.2)
  have cd : Continuous d := (continuous_re.comp z.continuous).abs.max (continuous_im.comp z.continuous).abs
  let X (s : unitInterval) := (z s).re/d s
  let Y (s : unitInterval) := (z s).im/d s
  have cx : Continuous X := (continuous_re.comp z.continuous).div cd (fun s => (dp s).ne')
  have cy : Continuous Y := (continuous_im.comp z.continuous).div cd (fun s => (dp s).ne')
  have bound (a r : ℝ) (p : 0<r) (h : |a|≤r) : |a/r|≤1 := by
    rw [abs_div,abs_of_pos p,div_le_one p]
    exact h
  let U (s : unitInterval) : unitInterval := ⟨(1-Y s)/2,by
    have b := abs_le.mp (bound _ _ (dp s) (le_max_right |(z s).re| |(z s).im|))
    change 0≤(1-(z s).im/d s)/2 ∧ (1-(z s).im/d s)/2≤1
    constructor <;> linarith⟩
  let V (s : unitInterval) : unitInterval := ⟨(1+X s)/2,by
    have b := abs_le.mp (bound _ _ (dp s) (le_max_left |(z s).re| |(z s).im|))
    change 0≤(1+(z s).re/d s)/2 ∧ (1+(z s).re/d s)/2≤1
    constructor <;> linarith⟩
  let e : C(unitInterval,unitInterval × unitInterval) := ⟨fun s => (U s,V s),
    (((continuous_const.sub cy).div_const 2).subtype_mk _).prodMk (((continuous_const.add cx).div_const 2).subtype_mk _)⟩
  refine ⟨e,?_,fun s => ?_⟩
  · apply Prod.ext <;> apply Subtype.ext <;> simp only [e,U,V,X,Y,d,closed,ContinuousMap.coe_mk]
  · change SignedSquareBoundary (U s,V s) (z s)
    rcases le_total |(z s).re| |(z s).im| with him|hre
    · have eq : d s=|(z s).im| := max_eq_right him
      rcases lt_or_ge (z s).im 0 with neg|pos
      · have ratio : Y s= -1 := (div_eq_iff (dp s).ne').mpr (by rw [eq,abs_of_neg neg]; ring)
        exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext (by change (1-Y s)/2=1; rw [ratio]; norm_num),neg⟩))
      · have strict : 0<(z s).im := by simpa only [eq,abs_of_nonneg pos] using dp s
        have ratio : Y s=1 := (div_eq_iff (dp s).ne').mpr (by rw [eq,abs_of_nonneg pos,one_mul])
        exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext (by change (1-Y s)/2=0; rw [ratio]; norm_num),strict⟩))
    · have eq : d s=|(z s).re| := max_eq_left hre
      rcases lt_or_ge (z s).re 0 with neg|pos
      · have ratio : X s= -1 := (div_eq_iff (dp s).ne').mpr (by rw [eq,abs_of_neg neg]; ring)
        exact Or.inl ⟨Subtype.ext (by change (1+X s)/2=0; rw [ratio]; norm_num),neg⟩
      · have strict : 0<(z s).re := by simpa only [eq,abs_of_nonneg pos] using dp s
        have ratio : X s=1 := (div_eq_iff (dp s).ne').mpr (by rw [eq,abs_of_nonneg pos,one_mul])
        exact Or.inr (Or.inl ⟨Subtype.ext (by change (1+X s)/2=1; rw [ratio]; norm_num),strict⟩)

end TwoAxisHelicoid
