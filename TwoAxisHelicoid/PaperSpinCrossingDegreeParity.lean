import TwoAxisHelicoid.PaperSimpleZeroSpinParity
import TwoAxisHelicoid.PlaneOrientationCircleDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A regular fiber of a continuous circle map counts its real-lift degree
modulo two, with the count taken on the actual parameter circle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

theorem spin_sin_lift_zero_iff (r : ℝ) :
    Real.sin (r*Real.pi)=0 ↔ (r:OrientationCircle)=0 := by
  rw [Real.sin_eq_zero_iff,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n,by simpa using mul_right_cancel₀ Real.pi_ne_zero e⟩
  · rintro ⟨n,e⟩
    have e' : (n:ℝ)=r := by simpa using e
    exact ⟨n,congrArg (·*Real.pi) e'⟩

theorem spinSignBit_shifted_sine (r : ℝ) (n : ℤ) (h : Real.sin (r*Real.pi)≠0) :
    spinSignBit (Real.sin (r*Real.pi))+spinSignBit (Real.sin ((r+n)*Real.pi))=(n:ZMod 2) := by
  rw [add_mul,Real.sin_add_int_mul_pi]
  rcases Int.even_or_odd n with even|odd
  · rw [even.neg_one_zpow,one_mul,even.intCast_zmod_two]
    unfold spinSignBit
    split <;> decide
  · rw [odd.neg_one_zpow,neg_one_mul,odd.intCast_zmod_two]
    rcases lt_or_gt_of_ne h with neg|pos
    · simp [spinSignBit,neg,not_lt_of_gt (neg_pos.mpr neg)]
    · simp [spinSignBit,not_lt_of_gt pos,neg_lt_zero.mpr pos]

theorem spin_lift_sine_regular {F : ℝ→ℝ} {x v : ℝ} (hd : HasDerivAt F v x) (nz : v≠0) (zero : (F x:OrientationCircle)=0) :
    ∃ w : ℝ, w≠0 ∧ HasDerivAt (fun t=>Real.sin (F t*Real.pi)) w x := by
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp zero
  have e : (k:ℝ)=F x := by simpa using hk
  have cs : Real.cos (F x*Real.pi)≠0 := by rw [←e,Real.cos_int_mul_pi];exact zpow_ne_zero _ (by norm_num)
  exact ⟨_,mul_ne_zero cs (mul_ne_zero nz Real.pi_ne_zero),(hd.mul_const Real.pi).sin⟩

theorem transverse_circle_fiber_ncard_eq_lift_degree
    (u : C(OrientationCircle,OrientationCircle)) (F : ℝ→ℝ) (cf : Continuous F) (proj : ∀ t,(F t:OrientationCircle)=u (t:OrientationCircle))
    (n : ℤ) (period : ∀ t : ℝ,F (t+1)=F t+n)
    (finite : (u ⁻¹' {0}).Finite) (regular : ∀ x : ℝ,u (x:OrientationCircle)=0 → ∃ v : ℝ,v≠0 ∧ HasDerivAt F v x) :
    ((u ⁻¹' {0}).ncard:ZMod 2)=(n:ZMod 2) := by
  classical
  let : Infinite (Ico (0:ℝ) (0+1)) := Set.Ico.infinite (by norm_num)
  let : Infinite OrientationCircle := Infinite.of_injective (AddCircle.equivIco (1:ℝ) 0).symm (AddCircle.equivIco (1:ℝ) 0).symm.injective
  obtain ⟨q,hq⟩ := finite.exists_notMem
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective q
  let Z := u ⁻¹' ({0}:Set OrientationCircle)
  let g := fun t : ℝ=>Real.sin (F t*Real.pi)
  let T := {t : ℝ | t∈Ioo a (a+1) ∧ g t=0}
  have z (t : ℝ) : g t=0 ↔ (t:OrientationCircle)∈Z := by
    change Real.sin (F t*Real.pi)=0 ↔ u (t:OrientationCircle)=0
    rw [spin_sin_lift_zero_iff,proj]
  have bij : BijOn (fun t : ℝ=>(t:OrientationCircle)) T Z := by
    refine ⟨fun t m=>(z t).mp m.2,?_,?_⟩
    · intro t mt s ms eq
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) ⟨mt.1.1.le,mt.1.2⟩ ⟨ms.1.1.le,ms.1.2⟩).mp eq
    · intro y ym
      let t := AddCircle.equivIco (1:ℝ) a y
      have quotient : (t.val:OrientationCircle)=y := AddCircle.coe_equivIco
      have low : a<t.val := lt_of_le_of_ne t.property.1 (by
        intro e
        apply hq
        have eq : (a:OrientationCircle)=y := e ▸ quotient
        exact eq ▸ ym)
      exact ⟨t.val,⟨⟨low,t.property.2⟩,(z _).mpr (quotient ▸ ym)⟩,quotient⟩
  have fin : T.Finite := bij.finite_iff_finite.mpr finite
  have non : g a≠0 := fun h=>hq ((z a).mp h)
  have endn : g (a+1)≠0 := by
    intro e
    apply hq
    simpa only [AddCircle.coe_add_period] using (z _).mp e
  have calc1 := spinSignBit_crossing_count g fin.toFinset a (a+1) (by linarith) (by dsimp [g];fun_prop) non endn
    (fun t=>fin.mem_toFinset) (by
      intro t ht
      have m := fin.mem_toFinset.mp ht
      have u0 := (z t).mp m.2
      obtain ⟨v,nv,hv⟩ := regular t u0
      obtain ⟨w,nw,hw⟩ := spin_lift_sine_regular hv nv (by rw [proj];exact u0)
      exact hasDerivAt_spinSignChangesAt hw nw m.2)
  have endv : g (a+1)=Real.sin ((F a+n)*Real.pi) := by simp only [g,period]
  rw [endv] at calc1
  rw [←bij.ncard_eq,Set.ncard_eq_toFinset_card T fin]
  exact calc1.trans (spinSignBit_shifted_sine (F a) n non)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.transverse_circle_fiber_ncard_eq_lift_degree
