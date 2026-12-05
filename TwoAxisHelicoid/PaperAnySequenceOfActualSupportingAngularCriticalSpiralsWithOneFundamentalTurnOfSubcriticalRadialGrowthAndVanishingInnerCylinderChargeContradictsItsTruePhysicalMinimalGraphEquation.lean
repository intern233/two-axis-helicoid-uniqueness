import TwoAxisHelicoid.PaperTrueAngularDefectPeaksOnOneActualShrinkingGapCannotPersistOnAnArbitrarilyPhasedSingleFundamentalTurnWithSubcriticalRadialPaymentsEvenIfTheAngularLocationOfThePeakNeverConverges
import TwoAxisHelicoid.PaperOnAMovingFamilyOfActualFundamentalTurnsASubcriticalRadialPowerBoundAndVanishingWeightedCostAtTheInnerCylinderProduceActualRelativeDefectPeaksDeepInsideTheSameTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff
theorem true_angular_critical_marks_cannot_persist_on_a_sequence_of_ordered_minimal_spirals_whose_relative_angular_defect_on_just_one_fundamental_turn_obeys_a_subcritical_radial_envelope_with_vanishing_inner_cylinder_charge
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(r y:ℕ→ℝ)(seed:ℕ→ℂ)(B:ℕ→ℝ){α θ:ℝ}(ap:0≤α)(ad:α≤θ)(t1:θ<1)(bp:∀i,0≤B i):
    let T:=2*Real.pi
    let x(i:ℕ)(z:ℂ):=z.re-r i
    let K(i:ℕ):={z:ℂ|0≤x i z ∧ z.im∈Icc (y i) (y i+T)}
    let A(i:ℕ)(z:ℂ):=fderiv ℝ (h i) z I
    let D(i:ℕ)(z:ℂ):=h i (z+T • I)-h i z
    let P(i:ℕ)(z:ℂ):=|A i z-D i z/T|/D i z
    (∀i,seed i∈K i ∧ A i (seed i)=0) → (∀i,∀z∈K i,0<D i z) →
    (∀i,∀z∈K i,P i z≤ B i*Real.exp (α*x i z)) →
    Tendsto (fun i=>B i*Real.exp (-θ*x i (seed i))) (l:Filter ℕ) (𝓝 0) →
    (∀w:ℕ→ℂ,(∀i,w i∈K i) → Tendsto (fun i=>x i (w i)) (l:Filter ℕ) atTop →
       (∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,ContDiffAt ℝ ∞ (h i) (w i+z) ∧
         coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧ sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧
         0<D i (w i+z)) ∧
       ∀R:ℝ,∃H:ℝ,0≤H ∧ ∀s>0,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
         (∀j,|parabolicD j (h i) (w i+z)|≤ s *Real.exp (w i+z).re) ∧
         ∀j k,|parabolicD j (parabolicD k (h i)) (w i+z)|≤ H *Real.exp (w i+z).re) → False:=by
  intro T x K A D P start ord bound charge jets
  have tp:0<T:=by dsimp [T];positivity
  let c:=1/T
  have cp:0<c:=one_div_pos.mpr tp
  have hit(i:ℕ):c≤P i (seed i):=by
    have dp:=ord i _ (start i).1
    change 1/T≤|A i (seed i)-D i (seed i)/T|/D i (seed i)
    rw [(start i).2,zero_sub,abs_neg,abs_of_pos (div_pos dp tp)]
    exact le_of_eq (by field_simp)
  obtain ⟨w,selected,far,localPrice⟩:=a_radial_growth_budget_with_a_subcritical_exponent_and_a_vanishing_actual_inner_cylinder_charge_suffices_for_deep_relative_peak_selection_on_arbitrary_varying_fundamental_turns K P x seed B ap ad cp bp (fun i=>(start i).1) hit bound charge
  let a(i:ℕ):=|A i (w i)-D i (w i)/T|
  have dp(i:ℕ):0<D i (w i):=ord _ _ (selected i).1
  have paid(i:ℕ):c/2 < a i/D i (w i):=(selected i).2
  have pos(i:ℕ):0<a i:=by simpa only [zero_mul] using (lt_div_iff₀ (dp i)).mp ((half_pos cp).trans (paid i))
  have pay(i:ℕ): D i (w i)/a i≤2*T:=by
    have ge:= (lt_div_iff₀ (dp i)).mp (paid i)
    change (1/T/2)*D i (w i)<a i at ge
    apply (div_le_iff₀ (pos i)).mpr
    field_simp at ge
    nlinarith only [ge]
  let b(i:ℕ):=y i-(w i).im
  have bt(i:ℕ):b i∈Icc (-T) 0:=by
    obtain ⟨_,lo,hi⟩:=(selected i).1
    change -T≤y i-(w i).im ∧ y i-(w i).im≤0
    constructor <;> linarith
  obtain ⟨geom,jet⟩:=jets w (fun i=>(selected i).1) far
  apply any_single_material_fundamental_turn_containing_a_selected_defect_peak_at_any_phase_is_enough_to_exclude_subcritical_radial_growth_of_its_true_relative_angular_velocity l h w (C:=4) (by norm_num) (ap.trans ad) t1 (2*T) b bt
  · intro i;simpa only [add_zero] using And.intro (dp i) (pos i)
  · exact .of_forall (fun i=>by simpa only [add_zero] using pay i)
  · exact geom
  · intro R
    filter_upwards [far.eventually_gt_atTop R] with i deep z hz lo hi
    let q:=w i+z
    have qr:x i q=x i (w i)+z.re:=by dsimp only [x,q];rw [Complex.add_re];ring
    have xp:0≤x i q:=by
      rw [qr]
      linarith only [deep,mem_ball_zero_iff.mp hz,Complex.abs_re_le_norm z,neg_abs_le z.re]
    have qk:q∈K i:=by
      refine ⟨xp,?_,?_⟩
      · change y i≤(w i+z).im
        rw [Complex.add_im]
        change y i-(w i).im≤z.im at lo
        linarith
      · change (w i+z).im≤y i+T
        rw [Complex.add_im]
        change z.im≤y i-(w i).im+T at hi
        linarith
    have dz:0<D i q:=ord i q qk
    have rad:dist (x i q) (x i (w i))=|z.re|:=by rw [Real.dist_eq,qr,add_sub_cancel_left]
    have cost:=localPrice i q qk
    rw [rad] at cost
    change |A i q-D i q/T| /D i q≤ 2*(a i/D i (w i))*Real.exp (θ*|z.re|) at cost
    have defe:=(div_le_iff₀ dz).mp cost
    let E:=Real.exp (θ*|z.re|)
    have e1:1≤E:=Real.one_le_exp (mul_nonneg (ap.trans ad) (abs_nonneg _))
    have base:c≤2*(a i/D i (w i))*E:=by
      have pp:=paid i
      have ne:0≤2*(a i/D i (w i)):=mul_nonneg (by norm_num) (div_nonneg (pos i).le (dp i).le)
      have stretch:=le_mul_of_one_le_right ne e1
      linarith only [pp,stretch]
    have cover:D i q/T≤(2*(a i/D i (w i))*E)*D i q:=by
      rw [show D i q/T=c*D i q by dsimp only [c];ring]
      exact mul_le_mul_of_nonneg_right base dz.le
    have tri:|A i q|≤|A i q-D i q/T|+D i q/T:=by
      have t:=abs_add_le (A i q-D i q/T) (D i q/T)
      simpa only [sub_add_cancel,abs_of_pos (div_pos dz tp)] using t
    change |A i q|≤4*E*(|A i (w i+0)-D i (w i+0)/T|/D i (w i+0))*D i q
    simp only [add_zero]
    change |A i q|≤4*E*(a i/D i (w i))*D i q
    change |A i q-D i q/T|≤2*(a i/D i (w i))*E*D i q at defe
    linarith only [tri,defe,cover]
  · exact jet
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_angular_critical_marks_cannot_persist_on_a_sequence_of_ordered_minimal_spirals_whose_relative_angular_defect_on_just_one_fundamental_turn_obeys_a_subcritical_radial_envelope_with_vanishing_inner_cylinder_charge
