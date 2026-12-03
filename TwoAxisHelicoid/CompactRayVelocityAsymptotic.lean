module

public import TwoAxisHelicoid.UniformHorizontalCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace TwoAxisHelicoid
open Complex Filter Set Topology
open scoped RealInnerProductSpace Topology

/-- A joint continuous expansion through reciprocal infinity controls the
two real cone inequalities uniformly over a compact family of rays. -/
theorem compact_velocity_amplitude_cone {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {A B : ℝ × X → ℂ} (regular : ∀ x∈K,
      ContinuousAt A (0,x) ∧ A (0,x)=1 ∧ ContinuousAt B (0,x))
    {e : ℝ → ℂ} (tiny : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ t : ℝ in atTop, ∀ x∈K,
      let q := A (t⁻¹,x)+e t*B (t⁻¹,x)
      1/2<q.re+q.im ∧ 1/2<q.re-q.im := by
  let V (p : (ℝ × ℂ) × X) := A (p.1.1,p.2)+p.1.2*B (p.1.1,p.2)
  have near : ∀ᶠ s : ℝ × ℂ in 𝓝 (0,0), ∀ x∈K,
      1/2<(V (s,x)).re+(V (s,x)).im ∧ 1/2<(V (s,x)).re-(V (s,x)).im := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have atx := regular x hx
    have c : Continuous (fun p : (ℝ × ℂ) × X => (p.1.1,p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have cv : ContinuousAt V ((0,0),x) :=
      (atx.1.comp_of_eq (c.continuousAt (x:=((0,0),x))) rfl).add ((continuous_snd.comp continuous_fst).continuousAt.mul
        (atx.2.2.comp_of_eq (c.continuousAt (x:=((0,0),x))) rfl))
    have val : V ((0,0),x)=1 := by simp [V,atx.2.1]
    exact (((continuous_re.continuousAt.comp cv).add (continuous_im.continuousAt.comp cv)).eventually
        (lt_mem_nhds (by change (1:ℝ)/2 < (V ((0,0),x)).re + (V ((0,0),x)).im; rw [val]; norm_num))).and
      (((continuous_re.continuousAt.comp cv).sub (continuous_im.continuousAt.comp cv)).eventually
        (lt_mem_nhds (by change (1:ℝ)/2 < (V ((0,0),x)).re - (V ((0,0),x)).im; rw [val]; norm_num)))
  exact (tendsto_inv_atTop_zero.prodMk_nhds tiny).eventually near

private theorem common_scale_inner (P u v : ℂ) :
    inner ℝ (u*P) (v*P)=normSq P*inner ℝ u v := by
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- A measured dominant scale growing to positive infinity, with an
invertible leading direction varying over the height interval, gives
uniform escape and positive outward radial derivative for the original
spatial horizontal projection. No position expansion is assumed. -/
theorem compact_ray_velocity_gives_radial_growth {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {W D : X → ℝ → ℂ} {P : X → ℂ} (cP : ContinuousOn P K)
    (pne : ∀ x∈K, P x≠0) {A B : ℝ × X → ℂ} (amp : ∀ x∈K,
      ContinuousAt A (0,x) ∧ A (0,x)=1 ∧ ContinuousAt B (0,x))
    {U : ℝ → ℝ} {e : ℝ → ℂ} (grows : Tendsto U atTop atTop) (small : Tendsto e atTop (𝓝 0))
    (start : ∀ᶠ t : ℝ in atTop, ContinuousOn (fun x => W x t) K)
    (velocity : ∀ᶠ t : ℝ in atTop, ∀ x∈K, HasDerivAt (W x) (D x t) t ∧
      D x t/P x=(U t:ℂ)*(A (t⁻¹,x)+e t*B (t⁻¹,x))) :
    ∀ L : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x∈K, L<‖W x t‖ ∧ 0 < inner ℝ (W x t) (D x t) := by
  let Z (x : X) (t : ℝ) := W x t/P x
  let d (x : X) (t : ℝ) := D x t/P x
  have ci : ContinuousOn (fun x => (P x)⁻¹) K := cP.inv₀ pne
  obtain ⟨b,invBound⟩ := hk.exists_bound_of_continuousOn ci
  have cz : ∀ᶠ t : ℝ in atTop, ContinuousOn (fun x => Z x t) K :=
    start.mono (fun _ cw => cw.div cP pne)
  have cone : ∀ᶠ t : ℝ in atTop, ∀ x∈K, HasDerivAt (Z x) (d x t) t ∧
      1≤(d x t).re+(d x t).im ∧ 1≤(d x t).re-(d x t).im := by
    filter_upwards [compact_velocity_amplitude_cone hk amp small,grows.eventually_ge_atTop 2,velocity]
      with t close large speed
    intro x hx
    have points := speed x hx
    have h := close x hx
    refine ⟨points.1.div_const _,?_⟩
    let f := A (t⁻¹,x)+e t*B (t⁻¹,x)
    change 1/2<f.re+f.im ∧ 1/2<f.re-f.im at h
    change 1≤(D x t/P x).re+(D x t/P x).im ∧ 1≤(D x t/P x).re-(D x t/P x).im
    rw [points.2]
    change 1≤((U t:ℂ)*f).re+((U t:ℂ)*f).im ∧ 1≤((U t:ℂ)*f).re-((U t:ℂ)*f).im
    simp only [Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,←mul_add,←mul_sub]
    constructor
    · nlinarith [mul_nonneg (show 0≤U t from by linarith) (sub_nonneg.mpr h.1.le)]
    · nlinarith [mul_nonneg (show 0≤U t from by linarith) (sub_nonneg.mpr h.2.le)]
  intro L
  let Kb := max b 1
  have bp : 0<Kb := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [uniform_horizontal_cone_escape hk cz cone (L*Kb)] with t h
  intro x hx
  obtain ⟨size,pos⟩ := h x hx
  have bounded : ‖Z x t‖≤‖W x t‖*Kb := by
    change ‖W x t / P x‖ ≤ ‖W x t‖ * Kb
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left ((invBound x hx).trans (le_max_left _ _)) (norm_nonneg _)
  have scale := common_scale_inner (P x) (Z x t) (d x t)
  change inner ℝ (W x t/P x*P x) (D x t/P x*P x)=_ at scale
  rw [div_mul_cancel₀ _ (pne x hx),div_mul_cancel₀ _ (pne x hx)] at scale
  exact ⟨(lt_of_mul_lt_mul_right (size.trans_le bounded) bp.le),scale ▸ mul_pos (Complex.normSq_pos.mpr (pne x hx)) pos⟩

end TwoAxisHelicoid
