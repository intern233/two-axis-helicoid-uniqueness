import TwoAxisHelicoid.PaperHarmonicRegionGrowth

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology

private theorem harmonic_exterior_upper_growth {u : ℂ → ℝ} {r R c C : ℝ}
    (hr : r<R) (hR : 0<R) (cc : 0≤C)
    (har : ∀ z : ℂ, r<‖z‖ → HarmonicAt u z)
    (core : ∀ z : ℂ, ‖z‖=R → u z<c)
    (level : ∀ z : ℂ, R<‖z‖ → u z=c → ‖scalarComplexCoefficient u z‖≤C) :
    ∀ z : ℂ, R<‖z‖ → u z ≤ c + 2*‖z‖*C := by
  let U := {z : ℂ | R<‖z‖} ∩ u ⁻¹' Ioi c
  let v := fun z => u z-c
  have op : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (har z (hr.trans hz)).1.continuousAt.continuousWithinAt)
    (isOpen_lt continuous_const continuous_norm) isOpen_Ioi
  have extd (q : ℂ) (h : q∈closure U) : R≤‖q‖ :=
    closure_minimal (t := {z : ℂ | R≤‖z‖}) (fun z (h : z∈U) => (show R<‖z‖ from h.1).le)
      (isClosed_le continuous_const continuous_norm) h
  have hv : HarmonicOnNhd v (closure U) := fun z hz => (har z (hr.trans_le (extd z hz))).sub (harmonicAt_const c)
  have pos (p : ℂ) (hp : p∈U) : 0<v p := sub_pos.mpr hp.2
  have boundary (q : ℂ) (bq : q∈frontier U) : v q=0 ∧ ‖scalarComplexCoefficient v q‖≤C := by
    have qr := extd q bq.1
    have h := har q (hr.trans_le qr)
    have above : c≤u q := by
      by_contra! low
      obtain ⟨p,hp,below⟩ := ((mem_closure_iff_frequently.mp bq.1).and_eventually
        (h.1.continuousAt.tendsto.eventually (gt_mem_nhds low))).exists
      exact (not_lt_of_ge (show c≤u p from hp.2.le)) below
    have strict : R<‖q‖ := qr.lt_of_ne (fun eq => above.not_gt (core q eq.symm))
    have e : u q=c := by
      apply le_antisymm _ above
      by_contra! high
      exact bq.2 (op.interior_eq.symm ▸ (show q∈U from ⟨strict,high⟩))
    have d : fderiv ℝ v q=fderiv ℝ u q := ((h.1.differentiableAt two_ne_zero).hasFDerivAt.sub_const c).fderiv
    exact ⟨sub_eq_zero.mpr e,by simpa only [scalarComplexCoefficient,d] using level q strict e⟩
  intro z hz
  by_cases high : c<u z
  · have out : (0:ℂ)∉U := fun h => (not_lt_of_ge hR.le) (by simpa using h.1)
    have h := positive_harmonic_region_growth op hv pos boundary out z ⟨hz,high⟩
    simp only [v,dist_zero_right] at h
    linarith
  · exact (le_of_not_gt high).trans (le_add_of_nonneg_right (by positivity))

/-- Two level bounds imply linear growth of a real harmonic function in an
exterior disk, including functions with nonzero conjugate period. -/
theorem exterior_harmonic_growth_from_two_levels {u : ℂ → ℝ} {r R c C : ℝ}
    (hr : r<R) (hR : 0<R) (cc : 0≤C) (cp : 0≤c)
    (har : ∀ z : ℂ, r<‖z‖ → HarmonicAt u z)
    (core : ∀ z : ℂ, ‖z‖=R → |u z|<c)
    (level : ∀ z : ℂ, R<‖z‖ → |u z|=c → ‖scalarComplexCoefficient u z‖≤C) :
    ∀ z : ℂ, R<‖z‖ → |u z|≤c+2*‖z‖*C := by
  have plus := harmonic_exterior_upper_growth hr hR cc har (fun z h => (le_abs_self _).trans_lt (core z h))
    (fun z hz eq => level z hz (by rw [eq,abs_of_nonneg cp]))
  have minus := harmonic_exterior_upper_growth (u := fun w => -u w) hr hR cc
    (fun z h => (har z h).neg) (fun z h => (neg_le_abs _).trans_lt (core z h))
    (fun z hz eq => by
      have neg : u z= -c := neg_eq_iff_eq_neg.mp eq
      have diff := (har z (hr.trans hz)).1.differentiableAt two_ne_zero
      have d : scalarComplexCoefficient (fun w => -u w) z = -scalarComplexCoefficient u z := by
        have negD : fderiv ℝ (fun w => -u w) z = -(fderiv ℝ u z) := diff.hasFDerivAt.neg.fderiv
        simp only [scalarComplexCoefficient,negD,neg_apply,Complex.ofReal_neg]
        ring
      rw [d,norm_neg]
      exact level z hz (by rw [neg,abs_neg,abs_of_nonneg cp]))
  intro z hz
  exact abs_le.mpr ⟨neg_le.mp (minus z hz),plus z hz⟩

end TwoAxisHelicoid.Paper
