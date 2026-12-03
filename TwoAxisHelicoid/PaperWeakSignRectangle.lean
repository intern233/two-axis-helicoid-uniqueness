import TwoAxisHelicoid.PaperWeakSignEdge
import TwoAxisHelicoid.PaperBoundaryPunctureMaximum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology

/-- A uniform lower bound for Im H on a punctured upper half disk and real
values on its diameter give strict upper-half-plane positivity after adding
a linear holomorphic function with real slope. -/
theorem positive_upper_after_linear_correction {H : ℂ → ℂ} {R B : ℝ} (rp : 0<R) (bp : 0≤B)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ H z)
    (realLine : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → z.im=0 → (H z).im=0)
    (weak : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → -B≤(H z).im) :
    ∃ r K : ℝ, 0<r ∧ r<R ∧ 0≤K ∧ ∀ z : ℂ, ‖z‖<r → 0<z.im → 0<(H z).im+K*z.im := by
  let r := R/4
  have small : 0<r := by dsimp [r]; positivity
  have r2 : 2*r<R := by dsimp [r]; linarith
  let Q := {z : ℂ | |z.re|≤r ∧ 0≤z.im ∧ z.im≤r}
  let U := {z : ℂ | |z.re|<r ∧ 0<z.im ∧ z.im<r}
  have incl : U⊆Q := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  have op : IsOpen U := (isOpen_lt continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have cl : IsClosed Q := (isClosed_le continuous_re.abs continuous_const).inter
    ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const))
  have inQ : closure U ⊆ Q := closure_minimal incl cl
  have size (z : ℂ) (hq : z∈Q) : ‖z‖≤2*r := by
    have h := norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hq.2.1] at h
    linarith [hq.1,hq.2.2]
  have bounded : IsBounded U := isBounded_iff_forall_norm_le.mpr ⟨2*r,fun z h => size z (incl h)⟩
  have side (x : ℝ) (hx : |x|=r) :
      ∃ K : ℝ, 0≤K ∧ ∀ t∈Icc 0 r, |(H ((x:ℂ)+(t:ℂ)*I)).im|≤K*t := by
    have ne : x≠0 := fun h => by rw [h,abs_zero] at hx; exact small.ne hx
    apply imaginary_height_on_vertical_edge x small
    · intro t ht
      let z := (x:ℂ)+(t:ℂ)*I
      have re : z.re=x := by simp [z]
      have im : z.im=t := by simp [z]
      have nz : z≠0 := fun h => ne (re.symm.trans ((congrArg Complex.re h).trans rfl))
      exact hol z (norm_pos_iff.mpr nz) ((size z ⟨by rw [re]; exact hx.le,by rw [im]; exact ht.1,by rw [im]; exact ht.2⟩).trans_lt r2)
    · have n : ‖(x:ℂ)‖=r := by rw [Complex.norm_real,Real.norm_eq_abs,hx]
      apply realLine _ (n.symm ▸ small) (n.symm ▸ (by linarith : r<R)) (Complex.ofReal_im _)
  obtain ⟨p,_,ps⟩ := side r (abs_of_pos small)
  obtain ⟨m,_,ms⟩ := side (-r) (abs_neg r |>.trans (abs_of_pos small))
  let K := max (max p m) (B/r)
  have kp : p≤K := (le_max_left p m).trans (le_max_left _ _)
  have km : m≤K := (le_max_right p m).trans (le_max_left _ _)
  have kb : B/r≤K := le_max_right _ _
  have kn : 0≤K := (div_nonneg bp small.le).trans kb
  let f := fun z : ℂ => exp (I*(H z+(K:ℂ)*z))
  have nf (z : ℂ) : ‖f z‖ = Real.exp (-((H z).im+K*z.im)) := by
    simp [f,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have closedBound (z : ℂ) (hq : z∈Q) (nz : z≠0) : -B≤(H z).im := by
    by_cases pos : 0<z.im
    · exact weak _ (norm_pos_iff.mpr nz) ((size z hq).trans_lt r2) pos
    · rw [realLine z (norm_pos_iff.mpr nz) ((size z hq).trans_lt r2) (le_antisymm (le_of_not_gt pos) hq.2.1)]
      linarith
  have edge (z : ℂ) (hz : z∈frontier U) (nz : z≠0) : ‖f z‖≤1 := by
    have hq := inQ hz.1
    have outer : z∉U := fun h => hz.2 (op.interior_eq.symm ▸ h)
    have endpt : |z.re|=r ∨ z.im=0 ∨ z.im=r := by
      by_contra! h
      exact outer ⟨hq.1.lt_of_ne h.1,hq.2.1.lt_of_ne (Ne.symm h.2.1),hq.2.2.lt_of_ne h.2.2⟩
    rw [nf,Real.exp_le_one_iff,neg_nonpos]
    rcases endpt with side|flat|top
    · have cap : |(H z).im|≤K*z.im := by
        have e : (z.re:ℂ)+(z.im:ℂ)*I=z := Complex.re_add_im _
        by_cases rr : 0≤z.re
        · have x : z.re=r := (abs_of_nonneg rr).symm.trans side
          have v := ps z.im ⟨hq.2.1,hq.2.2⟩
          rw [←x,e] at v
          exact v.trans (mul_le_mul_of_nonneg_right kp hq.2.1)
        · have x : z.re= -r := by rw [abs_of_nonpos (le_of_not_ge rr)] at side; linarith
          have v := ms z.im ⟨hq.2.1,hq.2.2⟩
          rw [←x,e] at v
          exact v.trans (mul_le_mul_of_nonneg_right km hq.2.1)
      linarith [neg_le_abs (H z).im]
    · rw [realLine _ (norm_pos_iff.mpr nz) ((size z hq).trans_lt r2) flat,flat,mul_zero,add_zero]
    · have v := (div_le_iff₀ small).mp kb
      have lo := closedBound z hq nz
      rw [top]
      linarith
  have df : DifferentiableOn ℂ f U := by
    intro z hz
    have nz : z≠0 := fun h => hz.2.1.ne' (congrArg Complex.im h)
    exact (((hol z (norm_pos_iff.mpr nz) ((size z (incl hz)).trans_lt r2)).differentiableAt.add
      (differentiableAt_id.const_mul (K:ℂ))).const_mul I).cexp.differentiableWithinAt
  have cf (z : ℂ) (hz : z∈closure U) (nz : z≠0) : ContinuousWithinAt f (closure U) z := by
    exact ((((hol z (norm_pos_iff.mpr nz) ((size z (inQ hz)).trans_lt r2)).continuousAt.add
      (continuousAt_const.mul continuousAt_id)).const_mul I).cexp).continuousWithinAt
  have bf (z : ℂ) (hz : z∈closure U) : ‖f z‖≤max ‖f 0‖ (Real.exp B) := by
    by_cases nz : z=0
    · exact nz ▸ le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      rw [nf,Real.exp_le_exp]
      linarith [closedBound z (inQ hz) nz,mul_nonneg kn (inQ hz).2.1]
  refine ⟨r,K+1,small,by linarith,by linarith,?_⟩
  intro z sz pos
  have hu : z∈U := ⟨(abs_re_le_norm _).trans_lt sz,pos,(le_abs_self _).trans_lt ((abs_im_le_norm z).trans_lt sz)⟩
  have nz : z≠0 := fun h => pos.ne' (congrArg Complex.im h)
  have h := maximum_modulus_ignoring_zero bounded df cf bf edge z hu nz
  rw [nf,Real.exp_le_one_iff,neg_nonpos] at h
  linarith

end TwoAxisHelicoid.Paper
