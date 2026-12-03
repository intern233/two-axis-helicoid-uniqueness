module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

public section
namespace TwoAxisHelicoid
open Complex Set Topology
open scoped ContDiff

def heightStripAbscissa (h : ℝ) (v : unitInterval) : ℝ := (2*(v:ℝ)-1)*h

theorem height_strip_abscissa_mem {h : ℝ} (hp : 0≤h) (v : unitInterval) :
    heightStripAbscissa h v∈Icc (-h) h := by
  unfold heightStripAbscissa
  constructor <;> nlinarith only [mul_nonneg v.2.1 hp,mul_nonneg (sub_nonneg.mpr v.2.2) hp]

/-- Affinely interpolate a vertical parameter segment from positive
imaginary coordinate p to negative imaginary coordinate -q. -/
noncomputable def heightStripCap (x p q s : ℝ) : ℂ := (x:ℂ)+(((1-s)*p-s*q:ℝ):ℂ)*I

theorem height_strip_cap_parts (x p q s : ℝ) :
    (heightStripCap x p q s).re=x ∧ (heightStripCap x p q s).im=(1-s)*p-s*q := by
  simp [heightStripCap,mul_re,mul_im]

theorem height_strip_cap_bounds {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (s : unitInterval) :
    -q≤(1-(s:ℝ))*p-(s:ℝ)*q ∧ (1-(s:ℝ))*p-(s:ℝ)*q≤p := by
  constructor <;> nlinarith only [mul_nonneg s.2.1 (add_nonneg hp hq),
    mul_nonneg (sub_nonneg.mpr s.2.2) (add_nonneg hp hq)]

/-- These caps are smooth embedded regular parameter arcs even at the
two endpoints of the closed segment. -/
theorem height_strip_cap_regular (x : ℝ) {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    ContDiff ℝ ∞ (heightStripCap x p q) ∧ Function.Injective (heightStripCap x p q) ∧
    ∀ s : ℝ, deriv (heightStripCap x p q) s≠0 := by
  have dn : -(p+q)≠0 := neg_ne_zero.mpr (add_pos hp hq).ne'
  refine ⟨by unfold heightStripCap; apply ContDiff.add contDiff_const; apply ContDiff.mul _ contDiff_const; exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_id).mul contDiff_const).sub (contDiff_id.mul contDiff_const)),?_,?_⟩
  · intro s t eq
    have h := congrArg Complex.im eq
    rw [(height_strip_cap_parts _ _ _ _).2,(height_strip_cap_parts _ _ _ _).2] at h
    have prod : (p+q)*(t-s)=0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (add_pos hp hq).ne')).symm
  · intro s
    have d : HasDerivAt (fun u : ℝ => (1-u)*p-u*q) (-(p+q)) s := by
      have h1 : HasDerivAt (fun u : ℝ => 1-u) (-1) s := by exact HasDerivAt.const_sub 1 (hasDerivAt_id s)
      rw [show -(p+q)=(-1)*p-1*q by ring]
      exact HasDerivAt.sub (h1.mul_const p) ((hasDerivAt_id s).mul_const q)
    have h : HasDerivAt (fun u : ℝ => (x:ℂ)+(((1-u)*p-u*q:ℝ):ℂ)*I) ((-(p+q):ℝ)*I) s := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s d).mul_const I).const_add (x:ℂ)
    change deriv (fun u : ℝ => (x:ℂ)+(((1-u)*p-u*q:ℝ):ℂ)*I) s≠0
    rw [h.deriv]
    exact mul_ne_zero (ofReal_ne_zero.mpr dn) I_ne_zero

noncomputable def heightStripRectangle (h : ℝ) (p q : C(unitInterval,ℝ)) :
    C(unitInterval × unitInterval,ℂ) :=
  ⟨fun z => heightStripCap (heightStripAbscissa h z.2) (p z.2) (q z.2) (z.1:ℝ),by
    unfold heightStripCap heightStripAbscissa
    fun_prop⟩

/-- The four parameter edges lie in the signed open half-planes:
this remains true when the two physical crossing times depend on height. -/
theorem height_strip_rectangle_sides {h : ℝ} (hp : 0<h) (p q : C(unitInterval,ℝ))
    (pos : ∀ v, 0<p v ∧ 0<q v) :
    (∀ u, (heightStripRectangle h p q (u,0)).re<0) ∧
    (∀ u, 0<(heightStripRectangle h p q (u,1)).re) ∧
    (∀ v, 0<(heightStripRectangle h p q (0,v)).im) ∧
    ∀ v, (heightStripRectangle h p q (1,v)).im<0 := by
  refine ⟨fun u => ?_,fun u => ?_,fun v => ?_,fun v => ?_⟩
  · change (heightStripCap _ _ _ _).re<0
    rw [(height_strip_cap_parts _ _ _ _).1]
    simpa [heightStripAbscissa] using neg_lt_zero.mpr hp
  · change 0<(heightStripCap _ _ _ _).re
    rw [(height_strip_cap_parts _ _ _ _).1]
    simpa [heightStripAbscissa] using hp
  · change 0<(heightStripCap _ _ _ ((0:unitInterval):ℝ)).im
    rw [(height_strip_cap_parts _ _ _ _).2]
    simpa using (pos v).1
  · change (heightStripCap _ _ _ ((1:unitInterval):ℝ)).im<0
    rw [(height_strip_cap_parts _ _ _ _).2]
    simpa using neg_lt_zero.mpr (pos v).2

end TwoAxisHelicoid
