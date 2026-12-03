import TwoAxisHelicoid.PaperRealEnergyChord

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Metric Complex Bornology
open scoped Topology Interval

def halfRectRadius (z : ℂ) : ℝ := max z.re |z.im|
def halfRectTail (R : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ R < halfRectRadius z}

theorem halfRectRadius_continuous : Continuous halfRectRadius :=
  continuous_re.max continuous_im.abs

theorem halfRectTail_measurable (R : ℝ) : MeasurableSet (halfRectTail R) :=
  (isClosed_le continuous_const continuous_re).measurableSet.inter
    (isOpen_lt continuous_const halfRectRadius_continuous).measurableSet

/-- Bounded total energy yields distant rectangular arcs whose entire image has
small diameter. The arclength is estimated on the actual, real-differentiable map. -/
theorem far_rectangle_small_image {f : ℂ → ℂ} {R : ℝ}
    (sm : ∀ z ∈ halfRectTail R, ContDiffAt ℝ 1 f z)
    (energy : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (halfRectTail R))
    (T : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∃ r : ℝ, T < r ∧ 0 < r ∧ ∀ z : ℂ, 0 ≤ z.re → halfRectRadius z = r →
      dist (f z) (f (r : ℂ)) < ε := by
  let D := (halfRectTail R).indicator (fun z => ‖fderiv ℝ f z‖ ^ 2)
  have nn (z : ℂ) : 0 ≤ D z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have de : Integrable D := energy.integrable_indicator (halfRectTail_measurable R)
  let J := fun x y : ℝ => D ⟨x, y⟩
  obtain ⟨r,large,rp,vi,pi,mi,total⟩ :=
    far_small_energy_slices (R:=max R T) de (show 0 < (ε / 2) ^ 2 by positivity)
  have rr := (le_max_left R T).trans_lt large
  let V := ∫ y, J r y
  let A := ∫ x, J x r
  let B := ∫ x, J x (-r)
  have vp : 0 ≤ V := integral_nonneg (fun _ => nn _)
  have ap : 0 ≤ A := integral_nonneg (fun _ => nn _)
  have bp : 0 ≤ B := integral_nonneg (fun _ => nn _)
  change r * (V + A + B) < (ε / 2) ^ 2 at total
  have short {d k : ℝ} (k0 : 0 ≤ k) (ke : k ≤ V + A + B) {s : ℝ} (sr : s ≤ r)
      (est : d ^ 2 ≤ s * k) : d < ε / 2 := by
    have h := (est.trans (mul_le_mul_of_nonneg_right sr k0)).trans_lt
      ((mul_le_mul_of_nonneg_left ke rp.le).trans_lt total)
    nlinarith
  refine ⟨r,(le_max_right R T).trans_lt large,rp,?_⟩
  intro z inside edge
  change max z.re |z.im| = r at edge
  have xr : z.re ≤ r := (le_max_left _ _).trans_eq edge
  have yr : |z.im| ≤ r := (le_max_right _ _).trans_eq edge
  have all : z.re = r ∨ |z.im| = r :=
    (le_total |z.im| z.re).elim (fun h => Or.inl ((max_eq_left h).symm.trans edge))
      (fun h => Or.inr ((max_eq_right h).symm.trans edge))
  let vert := fun y : ℝ => (⟨r,y⟩ : ℂ)
  have dv (y : ℝ) : HasDerivAt vert I y := by
    have eq : vert = fun t : ℝ => (r:ℂ) + I * t := by funext t; apply Complex.ext <;> simp [vert]
    rw [eq]
    simpa using ((hasDerivAt_id y).ofReal_comp.const_mul I).const_add (r:ℂ)
  have vmem (y : ℝ) : vert y ∈ halfRectTail R := ⟨rp.le,rr.trans_le (le_max_left _ _)⟩
  have vbound (y : ℝ) : ‖fderiv ℝ f (vert y)‖ ^ 2 ≤ J r y := by
    change _ ≤ D (vert y)
    simp [D, vmem]
  have vv := chord_le_full_real_energy (f:=f) Complex.norm_I dv vi (fun _ => nn _) (a:=z.im) (b:=0)
    (fun y _ => sm _ (vmem y)) (fun y _ => vbound y)
  have vshort : dist (f (vert z.im)) (f (r:ℂ)) < ε / 2 := by
    have eq0 : vert 0 = (r : ℂ) := by apply Complex.ext <;> rfl
    apply short vp (by linarith) yr
    simpa only [sub_zero,eq0,V,J] using vv
  have hshort : dist (f z) (f (vert z.im)) < ε / 2 := by
    rcases all with eq|eq
    · have zz : z = vert z.im := Complex.ext eq rfl
      rw [show f z = f (vert z.im) from congrArg f zz,dist_self]
      exact half_pos ep
    · let line := fun x : ℝ => (⟨x,z.im⟩ : ℂ)
      have dl (x : ℝ) : HasDerivAt line 1 x := by
        have el : line = fun t : ℝ => (t:ℂ) + I * z.im := by funext t; apply Complex.ext <;> simp [line]
        rw [el]
        exact (hasDerivAt_id x).ofReal_comp.add_const _
      have mem {x : ℝ} (hx : x ∈ uIcc z.re r) : line x ∈ halfRectTail R :=
        ⟨inside.trans ((uIcc_of_le xr ▸ hx).1),rr.trans_le (eq ▸ le_max_right x |z.im|)⟩
      have hb {x : ℝ} (hx : x ∈ uIcc z.re r) : ‖fderiv ℝ f (line x)‖ ^ 2 ≤ J x z.im := by
        change _ ≤ D (line x)
        simp [D,mem hx]
      have disp (ji : Integrable (fun x => J x z.im)) :=
        chord_le_full_real_energy (f:=f) (norm_one : ‖(1:ℂ)‖=1) dl ji (fun _ => nn _) (a:=z.re) (b:=r)
          (fun _ hx => sm _ (mem hx)) (fun _ hx => hb hx)
      have dx : |z.re - r| ≤ r := by rw [abs_of_nonpos (sub_nonpos.mpr xr)]; linarith
      rcases (abs_eq rp.le).mp eq with plus|minus
      · apply short ap (by linarith) dx
        have ex := disp (plus ▸ pi)
        change dist (f z) (f (vert z.im)) ^ 2 ≤ |z.re-r| * (∫ x, J x z.im) at ex
        simpa only [plus,A,vert] using ex
      · apply short bp (by linarith) dx
        have ex := disp (minus ▸ mi)
        change dist (f z) (f (vert z.im)) ^ 2 ≤ |z.re-r| * (∫ x, J x z.im) at ex
        simpa only [minus,B,vert] using ex
  linarith [dist_triangle (f z) (f (vert z.im)) (f (r:ℂ))]

end TwoAxisHelicoid.Paper
