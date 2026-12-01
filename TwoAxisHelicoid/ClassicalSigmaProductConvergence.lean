import TwoAxisHelicoid.CanonicalSigmaFactor
import TwoAxisHelicoid.NormallyConvergentComplexProducts
import TwoAxisHelicoid.RhombicLattice
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Normal convergence of the literal canonical sigma product

No analytic product is supplied as an input. The actual factors have a
proved cubic remainder, the lattice's inverse-cubic norm series is summable,
and each bounded complex disk has an explicit finite-head/tail majorant.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology

noncomputable def classicalSigmaFactor (w z : ℂ) : ℂ := sigmaCanonicalFactor (z/w)

noncomputable def classicalSigmaProduct (L : PeriodPair) (z : ℂ) : ℂ :=
  z*∏' w : L.lattice, classicalSigmaFactor w z

@[simp] theorem classicalSigmaFactor_zero (z : ℂ) : classicalSigmaFactor 0 z=1 := by
  simp only [classicalSigmaFactor,div_zero,sigmaCanonicalFactor_zero]

theorem classicalSigmaFactor_analyticAt (w z : ℂ) : AnalyticAt ℂ (classicalSigmaFactor w) z := by
  exact (sigmaCanonicalFactor_analyticAt (z/w)).comp (f := fun v : ℂ => v/w) (x := z) (analyticAt_id.div_const)

/-- Every bounded disk has a summable nonnegative uniform majorant for the
factor-minus-one terms, including the finitely many short lattice vectors. -/
theorem classicalSigmaProduct_normal_majorant (L : PeriodPair) {r : ℝ} (hr : 0<r) :
    ∃ u : L.lattice → ℝ, Summable u ∧ (∀ w,0≤u w) ∧
      ∀ (w : L.lattice) (z : ℂ), ‖z‖<r → ‖classicalSigmaFactor w z-1‖≤u w := by
  classical
  obtain ⟨δ,C,hδ,hC,hbound⟩ := sigmaCanonicalFactor_cubic_bound
  let R := 2*r/δ
  have hR : 0<R := div_pos (by positivity) hδ
  have large (w : L.lattice) (hw : R<‖(w:ℂ)‖) (z : ℂ) (hz : ‖z‖<r) :
      ‖classicalSigmaFactor w z-1‖≤C*r^3*‖(w:ℂ)‖^(-3:ℝ) := by
    have hwpos : 0<‖(w:ℂ)‖ := hR.trans hw
    have hzw : ‖z/(w:ℂ)‖<δ := by
      rw [norm_div,div_lt_iff₀ hwpos]
      have hh : 2*r<‖(w:ℂ)‖*δ := (div_lt_iff₀ hδ).mp hw
      nlinarith
    calc
      ‖classicalSigmaFactor w z-1‖ ≤ C*‖z/(w:ℂ)‖^3 := hbound _ hzw
      _ ≤ C*(r/‖(w:ℂ)‖)^3 := by rw [norm_div]; gcongr
      _ = C*r^3*‖(w:ℂ)‖^(-3:ℝ) := by
        rw [Real.rpow_neg (norm_nonneg _),Real.rpow_ofNat]
        ring
  have head (w : L.lattice) : ∃ B : ℝ, ∀ z ∈ Metric.closedBall (0:ℂ) r,
      ‖classicalSigmaFactor w z-1‖≤B :=
    (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
      ((show Continuous (classicalSigmaFactor w) from
        continuous_iff_continuousAt.mpr fun z => (classicalSigmaFactor_analyticAt w z).continuousAt).sub
          continuous_const).continuousOn
  choose B hB using head
  let v : L.lattice → ℝ := fun w => if ‖(w:ℂ)‖≤R then max 0 (B w) else 0
  have hs : Function.HasFiniteSupport v := by
    apply ((isCompact_iff_finite.mp (isCompact_closedBall (0:L.lattice) R))).subset
    intro w hw
    change v w≠0 at hw
    by_contra h
    have hnorm : ¬‖(w:ℂ)‖≤R := by simpa only [Metric.mem_closedBall,dist_zero_right] using! h
    exact hw (by simp only [v,ite_eq_right hnorm])
  let u : L.lattice → ℝ := fun w => C*r^3*‖(w:ℂ)‖^(-3:ℝ)+v w
  have htail : Summable (fun w : L.lattice => C*r^3*‖(w:ℂ)‖^(-3:ℝ)) :=
    (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _
  have hv0 (w : L.lattice) : 0≤v w := by dsimp [v]; split_ifs <;> positivity
  have hu0 (w : L.lattice) : 0≤u w := by dsimp [u]; exact add_nonneg (by positivity) (hv0 w)
  refine ⟨u,htail.add (summable_of_hasFiniteSupport hs),hu0,fun w z hz => ?_⟩
  by_cases hw : ‖(w:ℂ)‖≤R
  · have hb := hB w z (by simpa only [Metric.mem_closedBall,dist_zero_right] using! hz.le)
    dsimp [u,v]
    rw [ite_eq_left hw]
    exact hb.trans ((le_max_right _ _).trans (le_add_of_nonneg_left (by positivity)))
  · exact (large w (lt_of_not_ge hw) z hz).trans (le_add_of_nonneg_right (hv0 w))

/-- Absolute normal summability of all canonical factors minus one. -/
theorem classicalSigmaProduct_summable_norm (L : PeriodPair) (z : ℂ) :
    Summable (fun w : L.lattice => ‖classicalSigmaFactor w z-1‖) := by
  obtain ⟨u,hu,_,hb⟩ := classicalSigmaProduct_normal_majorant L
    (show 0<‖z‖+1 by positivity)
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hb w z (by linarith))

/-- The product in DLMF 23.2.6 is a genuine convergent unordered product. -/
theorem classicalSigmaProduct_multipliable (L : PeriodPair) (z : ℂ) :
    Multipliable (fun w : L.lattice => classicalSigmaFactor w z) := by
  simpa only [add_sub_cancel] using
    multipliable_one_add_of_summable (classicalSigmaProduct_summable_norm L z)

/-- Uniform convergence of actual finite products on every bounded disk. -/
theorem classicalSigmaProduct_uniform (L : PeriodPair) {r : ℝ} (hr : 0<r) :
    TendstoUniformlyOn (fun s : Finset L.lattice => fun z => ∏ w ∈ s,classicalSigmaFactor w z)
      (fun z => ∏' w : L.lattice,classicalSigmaFactor w z) atTop (Metric.ball 0 r) := by
  obtain ⟨u,hu,hu0,hb⟩ := classicalSigmaProduct_normal_majorant L hr
  simpa only [add_sub_cancel] using normally_convergent_complex_product
    (fun w : L.lattice => fun z => classicalSigmaFactor w z-1) u hu hu0
    (fun w z hz => hb w z (by simpa only [Metric.mem_ball,dist_zero_right] using hz))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.classicalSigmaProduct_uniform
#print axioms TwoAxisHelicoid.classicalSigmaProduct_multipliable
