import TwoAxisHelicoid.PaperSmoothCrossingModel
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff Topology
def spinSaddleBump (a x:ℝ):ℝ := Real.smoothTransition (2-(x/a)^2)

theorem spinSaddleBump_smooth (a:ℝ):ContDiff ℝ ∞ (spinSaddleBump a) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const a).pow 2))

theorem spinSaddleBump_bounds (a x:ℝ):spinSaddleBump a x∈Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem spinSaddleBump_plateau {a x:ℝ} (ap:0<a) (small:|x|≤a):spinSaddleBump a x=1 := by
  have v:|x/a|≤1 := by rw [abs_div,abs_of_pos ap];exact (div_le_one ap).mpr small
  have m:=abs_le.mp v
  exact Real.smoothTransition.one_of_one_le (by nlinarith [mul_nonneg (sub_nonneg.mpr m.2) (show 0≤1+x/a by linarith [m.1])])

theorem spinSaddleBump_zero {a x:ℝ} (ap:0<a) (large:2*a≤|x|):spinSaddleBump a x=0 := by
  have v:2≤|x/a| := by rw [abs_div,abs_of_pos ap];exact (le_div_iff₀ ap).mpr large
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (x/a),sq_nonneg (|x/a|-2)])

def spinSaddleGraph (a e x:ℝ):ℝ := √(x^2+e*spinSaddleBump a x)

theorem spinSaddleGraph_positive {a e:ℝ} (ap:0<a) (ep:0<e) (x:ℝ):0<x^2+e*spinSaddleBump a x := by
  by_cases eq:x=0
  · subst x;rw [spinSaddleBump_plateau ap (by simpa using ap.le)];positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero eq) (mul_nonneg ep.le (spinSaddleBump_bounds a x).1)

theorem spinSaddleGraph_smooth {a e:ℝ} (ap:0<a) (ep:0<e):ContDiff ℝ ∞ (spinSaddleGraph a e) := by
  apply ContDiff.sqrt ((contDiff_id.pow 2).add (contDiff_const.mul (spinSaddleBump_smooth a)))
  exact fun x=>(spinSaddleGraph_positive ap ep x).ne'

theorem spinSaddleGraph_square {a e:ℝ} (ap:0<a) (ep:0<e) (x:ℝ):
    (spinSaddleGraph a e x)^2=x^2+e*spinSaddleBump a x := Real.sq_sqrt (spinSaddleGraph_positive ap ep x).le

theorem spinSaddleGraph_tails {a e x:ℝ} (ap:0<a) (large:2*a≤|x|):spinSaddleGraph a e x=|x| := by
  simp only [spinSaddleGraph,spinSaddleBump_zero ap large,mul_zero,add_zero,Real.sqrt_sq_eq_abs]

/-- In exact real Morse coordinates the localized fiber is two smooth
graphs. The second cutoff only localizes the ambient deformation, and is
identically one wherever it could alter the resolved arcs. -/
theorem spinSaddleGraph_level {a e:ℝ} (ap:0<a) (ep:0<e) (small:e≤a^2) (x y:ℝ) :
    x^2-y^2=e*(spinSaddleBump a y*spinSaddleBump (3*a) x) ↔
      x=spinSaddleGraph a e y ∨ x= -spinSaddleGraph a e y := by
  have bound (t:ℝ) : 0≤spinSaddleBump a t ∧ spinSaddleBump a t≤1 := spinSaddleBump_bounds a t
  have ident (z:ℝ) (h:x^2-y^2=e*(spinSaddleBump a y*z)) (z0:0≤z) (z1:z≤1) :
      spinSaddleBump a y*spinSaddleBump (3*a) x=spinSaddleBump a y := by
    by_cases zero:spinSaddleBump a y=0
    · simp [zero]
    · have ya:|y|<2*a := lt_of_not_ge (fun m=>zero (spinSaddleBump_zero ap m))
      have q:=(mul_le_of_le_one_left z0 (bound y).2).trans z1
      have y2:=mul_self_le_mul_self (abs_nonneg y) ya.le
      have x2:x^2≤y^2+e := by nlinarith [mul_le_mul_of_nonneg_left q ep.le]
      have x3:|x|≤3*a := by nlinarith [sq_abs x,sq_abs y,abs_nonneg x,sq_nonneg (|x|-3*a)]
      rw [spinSaddleBump_plateau (by positivity) x3,mul_one]
  have eq:=spinSaddleGraph_square ap ep y
  constructor
  · intro h
    rw [ident _ h (spinSaddleBump_bounds _ _).1 (spinSaddleBump_bounds _ _).2] at h
    have z:(x-spinSaddleGraph a e y)*(x+spinSaddleGraph a e y)=0 := by nlinarith
    rcases mul_eq_zero.mp z with z|z
    · left; linarith
    · right; linarith
  · intro h
    have x2:x^2-y^2=e*spinSaddleBump a y := by rcases h with h|h <;> rw [h] <;> nlinarith
    rw [ident 1 (by simpa only [mul_one] using x2) zero_le_one le_rfl,x2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleGraph_level
#print axioms TwoAxisHelicoid.Paper.spinSaddleGraph_smooth
