import TwoAxisHelicoid.PaperAnySequenceOfActualSupportingAngularCriticalSpiralsWithOneFundamentalTurnOfSubcriticalRadialGrowthAndVanishingInnerCylinderChargeContradictsItsTruePhysicalMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff
theorem genuine_angular_critical_support_marks_cannot_persist_when_the_absolute_angular_velocity_and_the_reciprocal_of_the_true_turn_gap_have_radial_powers_summing_to_less_than_one_and_the_actual_varying_inner_charges_vanish
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(r y:ℕ→ℝ)(seed:ℕ→ℂ)(U d:ℕ→ℝ){α β θ:ℝ}(ap:0≤α)(bp:0≤β)(ad:α+β≤θ)(t1:θ<1)(un:∀i,0≤U i)(dp:∀i,0<d i):
    let T:=2*Real.pi
    let x(i:ℕ)(z:ℂ):=z.re-r i
    let K(i:ℕ):={z:ℂ|0≤x i z ∧ z.im∈Icc (y i) (y i+T)}
    let A(i:ℕ)(z:ℂ):=fderiv ℝ (h i) z I
    let D(i:ℕ)(z:ℂ):=h i (z+T • I)-h i z
    (∀i,seed i∈K i ∧ A i (seed i)=0) →
    (∀i,∀z∈K i,|A i z|≤ U i*Real.exp (α*x i z) ∧ d i*Real.exp (-β*x i z)≤D i z) →
    Tendsto (fun i=>(U i/d i+1/T)*Real.exp (-θ*x i (seed i))) (l:Filter ℕ) (𝓝 0) →
    (∀w:ℕ→ℂ,(∀i,w i∈K i) → Tendsto (fun i=>x i (w i)) (l:Filter ℕ) atTop →
       (∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,ContDiffAt ℝ ∞ (h i) (w i+z) ∧
         coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧ sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧
         0<D i (w i+z)) ∧
       ∀R:ℝ,∃H:ℝ,0≤H ∧ ∀s>0,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
         (∀j,|parabolicD j (h i) (w i+z)|≤ s *Real.exp (w i+z).re) ∧
         ∀j k,|parabolicD j (parabolicD k (h i)) (w i+z)|≤ H *Real.exp (w i+z).re) → False:=by
  intro T x K A D start radial charge field
  have tp:0<T:=by dsimp only [T];positivity
  have dn(i:ℕ)(z:ℂ)(hz:z∈K i):0<D i z:=(mul_pos (dp i) (Real.exp_pos _)).trans_le (radial i z hz).2
  apply true_angular_critical_marks_cannot_persist_on_a_sequence_of_ordered_minimal_spirals_whose_relative_angular_defect_on_just_one_fundamental_turn_obeys_a_subcritical_radial_envelope_with_vanishing_inner_cylinder_charge l h r y seed (fun i=>U i/d i+1/T) (add_nonneg ap bp) ad t1 (fun i=>add_nonneg (div_nonneg (un i) (dp i).le) (one_div_nonneg.mpr tp.le)) start dn _ charge field
  intro i z hz
  let t:=x i z
  let E:=Real.exp ((α+β)*t)
  have tn:0≤t:=hz.1
  have e1:1≤E:=Real.one_le_exp (mul_nonneg (add_nonneg ap bp) tn)
  have cost:=radial i z hz
  have lower:d i≤D i z*Real.exp (β*t):=by
    have h:=mul_le_mul_of_nonneg_right cost.2 (Real.exp_pos (β*t)).le
    change d i*Real.exp (-β*t)*Real.exp (β*t)≤_ at h
    simpa only [mul_assoc,←Real.exp_add,show -β*t+β*t=0 by ring,Real.exp_zero,mul_one] using h
  have raw:|A i z|≤(U i/d i*E)*D i z:=by
    have paid:U i*Real.exp (α*t)*d i≤U i*Real.exp (α*t)*(D i z*Real.exp (β*t)):=mul_le_mul_of_nonneg_left lower (mul_nonneg (un i) (Real.exp_pos _).le)
    have ab:E=Real.exp (α*t)*Real.exp (β*t):=by dsimp only [E];rw [add_mul,Real.exp_add]
    apply cost.1.trans
    rw [ab,show U i/d i*(Real.exp (α*t)*Real.exp (β*t))*D i z=(U i*Real.exp (α*t)*(D i z*Real.exp (β*t)))/d i by ring]
    exact (le_div_iff₀ (dp i)).mpr paid
  have dl:=dn i z hz
  have tri:=abs_sub (A i z) (D i z/T)
  rw [abs_of_pos (div_pos dl tp)] at tri
  change |A i z-D i z/T|/D i z≤(U i/d i+1/T)*E
  apply (div_le_iff₀ dl).mpr (tri.trans ?_)
  have stretch:D i z/T≤(1/T)*E*D i z:=by
    calc _=(1/T)*D i z:=by ring
         _≤_:=mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (one_div_nonneg.mpr tp.le) e1) dl.le
  linarith only [raw,stretch]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_angular_critical_support_marks_cannot_persist_when_the_absolute_angular_velocity_and_the_reciprocal_of_the_true_turn_gap_have_radial_powers_summing_to_less_than_one_and_the_actual_varying_inner_charges_vanish
