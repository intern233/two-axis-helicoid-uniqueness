import TwoAxisHelicoid.PaperActualImmersionSpinLift
import TwoAxisHelicoid.PaperPuncturedMultiplierBundle
import TwoAxisHelicoid.PaperSpinLiftUniqueness

/-! The two sections as actual sections of the pullback bundle over the
punctured torus, with its inherited topology and its literal quadratic map. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) (C : ℂ)

def paperPuncturedSpinorPair (i : Fin 2)
    (q : PuncturedPeriodTorus (rhombicPeriodPair t ht)) :
    PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m) q :=
  multiplierBundleFiberEquiv (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m) q.1
    (![paperSpinorOneSection ht a m C,paperSpinorTwoSection ht a m C] i q.1)

theorem paperPuncturedSpinorPair_continuous (i : Fin 2) :
    Continuous (fun q => (⟨q,paperPuncturedSpinorPair ht a m C i q⟩ :
      Bundle.TotalSpace ℂ (PuncturedMultiplierFiber (rhombicPeriodPair t ht)
        (latticeSpinParity (rhombicPeriodPair t ht) m)))) := by
  let L := rhombicPeriodPair t ht
  let χ := latticeSpinParity L m
  let S := ![paperSpinorOneSection ht a m C,paperSpinorTwoSection ht a m C] i
  have hc : Continuous (fun q : PuncturedPeriodTorus L => multiplierBundleSectionMap L χ S q.1) := by
    rw [continuous_iff_continuousAt]
    intro q
    have hi : ContinuousAt (multiplierBundleSectionMap L χ S) q.1 := by
      fin_cases i
      · exact (paperSpinorSections_analytic ht a m C q.1 q.2).1.continuousAt
      · exact (paperSpinorSections_analytic ht a m C q.1 q.2).2.continuousAt
    exact hi.comp continuous_subtype_val.continuousAt
  have hc' : Continuous (fun q : PuncturedPeriodTorus L =>
      (⟨multiplierBundleSectionMap L χ S q.1,q.2⟩ : PuncturedMultiplierLine L χ)) := hc.subtype_mk _
  exact (puncturedMultiplierTotalHomeomorph L χ).symm.continuous.comp hc'

theorem paperPuncturedSpinorPair_form_eq
    (q : PuncturedPeriodTorus (rhombicPeriodPair t ht)) :
    quadraticPairForm
      (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      (puncturedMultiplierCoefficient (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)) q
      (fun i => paperPuncturedSpinorPair ht a m C i q)=
    fun j => (show ℂ →L[ℂ] ℂ from spinPairCotangentForm (rhombicPeriodPair t ht)
      (latticeSpinParity (rhombicPeriodPair t ht) m)
      (paperSpinorOneSection ht a m C) (paperSpinorTwoSection ht a m C) q.1 j) 1 := by
  let L := rhombicPeriodPair t ht
  let χ := latticeSpinParity L m
  let S := paperSpinorOneSection ht a m C
  let T := paperSpinorTwoSection ht a m C
  let k := multiplierBundleFiberEquiv L χ q.1
  let x : ℂ := k (S q.1)
  let y : ℂ := k (T q.1)
  have hsum : (show ℂ from k ((S+T) q.1))=x+y := map_add k _ _
  have hdiff : (show ℂ from k ((S-T) q.1))=x-y := map_sub k _ _
  funext j
  fin_cases j
  · change x^2-y^2=x^2*1-y^2*1
    ring
  · change I*(x^2+y^2)=I*(x^2*1+y^2*1)
    ring
  · change (1/2:ℂ)*((x+y)^2-(x-y)^2)=
      (1/2:ℂ)*((show ℂ from k ((S+T) q.1))^2*1-(show ℂ from k ((S-T) q.1))^2*1)
    rw [hsum,hdiff]
    ring

theorem paperPuncturedSpinorPair_form (z : ℂ) (hz : z∉(rhombicPeriodPair t ht).lattice) :
    quadraticPairForm
      (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      (puncturedMultiplierCoefficient (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      (⟨periodTorusProjection (rhombicPeriodPair t ht) z,
        fun h => hz ((periodTorusProjection_eq_zero _ _).mp h)⟩ : PuncturedPeriodTorus _)
      (fun i => paperPuncturedSpinorPair ht a m C i _)=
        fun j => spinorCoordinateData t a m C z j/2 := by
  rw [paperPuncturedSpinorPair_form_eq]
  have hf := paperSpinorSections_form_pullback ht a m C z 1
  rw [(period_torus_projection_has_complex_mfderiv (rhombicPeriodPair t ht) z).mfderiv] at hf
  change (fun j => (show ℂ →L[ℂ] ℂ from spinPairCotangentForm (rhombicPeriodPair t ht)
    (latticeSpinParity (rhombicPeriodPair t ht) m)
    (paperSpinorOneSection ht a m C) (paperSpinorTwoSection ht a m C)
    (periodTorusProjection (rhombicPeriodPair t ht) z) j) 1)=
      (fun j => spinorCoordinateData t a m C z j*1/2) at hf
  simpa only [mul_one] using hf

theorem paperPuncturedSpinorPair_form_nonzero (ha : a∈Ioo (0:ℝ) 1) (hC : C≠0)
    (q : PuncturedPeriodTorus (rhombicPeriodPair t ht)) :
    quadraticPairForm
      (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      (puncturedMultiplierCoefficient (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)) q
      (fun i => paperPuncturedSpinorPair ht a m C i q)≠0 := by
  obtain ⟨z,hz⟩ := Quotient.exists_rep q.1
  change periodTorusProjection (rhombicPeriodPair t ht) z=q.1 at hz
  have hzL : z∉(rhombicPeriodPair t ht).lattice := by
    intro h
    exact q.2 (hz.symm.trans ((periodTorusProjection_eq_zero _ _).mpr h))
  have hq : q=(⟨periodTorusProjection (rhombicPeriodPair t ht) z,
      fun h => hzL ((periodTorusProjection_eq_zero _ _).mp h)⟩ : PuncturedPeriodTorus _) := Subtype.ext hz.symm
  rw [hq,paperPuncturedSpinorPair_form]
  intro hn
  apply spinorCoordinateData_ne_zero ht ha m hC hzL
  ext j
  have hj := congrFun hn j
  change spinorCoordinateData t a m C z j/2=0 at hj
  exact (div_eq_zero_iff).mp hj |>.resolve_right (by norm_num)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperPuncturedSpinorPair_continuous
#print axioms TwoAxisHelicoid.Paper.paperPuncturedSpinorPair_form_nonzero
