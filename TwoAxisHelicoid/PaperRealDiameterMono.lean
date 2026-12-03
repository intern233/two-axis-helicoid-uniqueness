import TwoAxisHelicoid.PaperUpperSignDerivative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

theorem real_diameter_strict_mono_on_puncture {H : ℂ → ℂ} {R : ℝ}
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ H z)
    (realpart : ∀ t : ℝ, 0 < |t| → |t|<R → (H t).im=0)
    (positive : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → 0<(H z).im) :
    StrictMonoOn (fun x : ℝ => (H x).re) (Ioo 0 R) ∧
    StrictMonoOn (fun x : ℝ => (H x).re) (Ioo (-R) 0) := by
  let U := {z : ℂ | 0<‖z‖ ∧ ‖z‖<R}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have localD (x : ℝ) (zp : 0 < |x|) (zs : |x|<R) :
      HasDerivAt (fun t : ℝ => (H t).re) (deriv H (x:ℂ)).re x ∧ 0<(deriv H (x:ℂ)).re := by
    have hx : (x:ℂ)∈U := by simpa only [U,mem_ofPred_eq,Complex.norm_real,Real.norm_eq_abs] using And.intro zp zs
    obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
    have sign := positive_real_derivative_on_diameter ep
      (fun z hz => hol z (sub hz).1 (sub hz).2)
      (fun t ht => realpart t (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (sub ht).1)
        (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (sub ht).2))
      (fun z hz => positive z (sub hz).1 (sub hz).2)
    have d := (hol (x:ℂ) hx.1 hx.2).hasDerivAt.scomp x (hasDerivAt_id x).ofReal_comp
    have g := reCLM.hasFDerivAt.comp_hasDerivAt x d
    change HasDerivAt (fun t : ℝ => (H t).re) (((1:ℂ) * deriv H x).re) x at g
    exact ⟨by simpa only [one_mul] using g,sign.1⟩
  have single (u v : ℝ) (range : ∀ x∈Ioo u v, 0 < |x| ∧ |x|<R) :
      StrictMonoOn (fun x : ℝ => (H x).re) (Ioo u v) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo u v)
    · intro x hx
      exact (localD x (range x hx).1 (range x hx).2).1.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨d,pos⟩ := localD x (range x (interior_subset hx)).1 (range x (interior_subset hx)).2
      rw [d.deriv]
      exact pos
  refine ⟨single 0 R (fun x h => by simpa only [abs_of_pos h.1] using And.intro h.1 h.2),single (-R) 0 ?_⟩
  intro x h
  rw [abs_of_neg h.2]
  exact ⟨neg_pos.mpr h.2,neg_lt.mp h.1⟩

/-- Each monotone branch at the puncture tends to a single extended real
value, hence the two branches together avoid a fixed real interval near zero. -/
theorem two_monotone_branches_omit_interval {f : ℝ → ℝ} {R : ℝ} (rp : 0<R)
    (pos : MonotoneOn f (Ioo 0 R)) (neg : MonotoneOn f (Ioo (-R) 0)) :
    ∃ s a b : ℝ, 0<s ∧ s<R ∧ a<b ∧ ∀ x : ℝ, 0 < |x| → |x|<s → f x∉Icc a b := by
  let t := R/2
  have tp : 0<t := half_pos rp
  have ts : t<R := half_lt_self rp
  let A := f t+1
  have low {x : ℝ} (xp : 0<x) (xt : x<t) : f x<A := (pos ⟨xp,xt.trans ts⟩ ⟨tp,ts⟩ xt.le).trans_lt (lt_add_one _)
  by_cases h : ∃ y∈Ioo (-R) (0:ℝ), A+1<f y
  · obtain ⟨y,yr,yval⟩ := h
    let s := min t (-y)
    have sp : 0<s := lt_min tp (neg_pos.mpr yr.2)
    refine ⟨s,A,A+1,sp,(min_le_left _ _).trans_lt ts,lt_add_one _,?_⟩
    intro x xn xs mem
    rcases lt_trichotomy x 0 with xneg|xeq|xpos
    · have yx : y<x := by have v := xs.trans_le (min_le_right t (-y)); rw [abs_of_neg xneg] at v; linarith
      exact (not_lt_of_ge mem.2) (yval.trans_le (neg yr ⟨yr.1.trans yx,xneg⟩ yx.le))
    · simp [xeq] at xn
    · exact (not_lt_of_ge mem.1) (low xpos (by simpa only [abs_of_pos xpos] using xs.trans_le (min_le_left t (-y))))
  · push Not at h
    refine ⟨t,A+2,A+3,tp,ts,by linarith,?_⟩
    intro x xn xs mem
    rcases lt_trichotomy x 0 with xneg|xeq|xpos
    · rw [abs_of_neg xneg] at xs
      have v := h x (show x∈Ioo (-R) 0 from ⟨by dsimp only [t] at xs; linarith,xneg⟩)
      linarith [mem.1]
    · simp [xeq] at xn
    · have v := low xpos (by simpa only [abs_of_pos xpos] using xs)
      linarith [mem.1]

end TwoAxisHelicoid.Paper
