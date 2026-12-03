import TwoAxisHelicoid.PaperTransverseCurveResolution

/-! Separation of the actual open smoothing branches from the retained original arcs. -/
noncomputable section
namespace TwoAxisHelicoid.Paper.CrossingAvoidance
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

private theorem crossingArm_le_two {s : ℝ} (h : s≤2) : crossingArm s≤2 := by
  by_cases hp : 0 ≤ s
  · exact (mul_le_of_le_one_right hp (Real.smoothTransition.le_one s)).trans h
  · rw [crossingArm_of_nonpos (le_of_lt (lt_of_not_ge hp))]
    norm_num

private theorem first_norm (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) : ‖crossingRoundFirst s‖≤4 := by
  have h := norm_add_le (-(crossingArm (1-s):ℂ)) ((crossingArm s:ℂ)*Complex.I)
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (crossingArm_nonneg _),Real.norm_of_nonneg (crossingArm_nonneg _)] at h
  have h₁ := crossingArm_le_two (show 1-s≤2 by linarith [hs.1])
  have h₂ := crossingArm_le_two hs.2
  exact h.trans (by linarith)

private theorem second_norm (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) : ‖crossingRoundSecond s‖≤4 := by
  rw [crossingRoundSecond,norm_neg]
  exact first_norm _ ⟨by linarith [hs.2],by linarith [hs.1]⟩

private theorem first_velocity_nonneg (s : ℝ) :
    0 ≤ (deriv crossingRoundFirst s).re ∧ 0 ≤ (deriv crossingRoundFirst s).im := by
  rw [(crossingRoundFirst_hasDeriv s).deriv]
  simpa using And.intro (crossingArm_deriv_nonneg (1-s)) (crossingArm_deriv_nonneg s)

private theorem second_velocity_nonneg (s : ℝ) :
    0 ≤ (deriv crossingRoundSecond s).re ∧ 0 ≤ (deriv crossingRoundSecond s).im := by
  rw [crossingRoundSecond_deriv]
  exact first_velocity_nonneg _

/-- Direct construction for arbitrary actual smooth germs with nonzero velocity determinant.
No straight-crossing normal form, separate smoothing, or nonvanishing of the new velocities
is assumed. The two germs need only be smooth on their given open parameter neighborhoods. -/
private theorem explicit_resolution {u v : ℝ → ℂ} {U V : Set ℝ}
    (ou : IsOpen U) (ov : IsOpen V) (zu : (0:ℝ)∈U) (zv : (0:ℝ)∈V)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v V)
    (N : Set ℂ) (hN : N ∈ 𝓝 (u 0)) (hcross : u 0=v 0)
    (transverse : crossingDeterminant (deriv u 0) (deriv v 0)≠0)
    (upper : ℝ) (hupp : 0<upper) :
    ∃ R : LocalOrientedCrossingResolution u v N,R.scale<upper ∧
      (∀ t,R.first t=crossingCoordinateMap u v ((R.scale:ℂ)*crossingRoundFirst t)) ∧
      ∀ t,R.second t=crossingCoordinateMap u v ((R.scale:ℂ)*crossingRoundSecond t) := by
  obtain ⟨r,e,hr,src,he,_,_,hcd,hdata⟩ := transverse_curve_germs_simultaneous_chart ou ov zu zv hu hv N hN hcross transverse
  let δ := min (r/8) (upper/2)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r/8 := min_le_left _ _
  have hδup : δ < upper := (min_le_right _ _).trans_lt (half_lt_self hupp)
  have hδc : (δ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  let f := crossingCoordinateMap u v
  let piece := fun (g : ℝ → ℂ) (t : ℝ) => f ((δ:ℂ)*g t)
  let C := crossingTangentCone (deriv u 0) (deriv v 0)
  let l := crossingConeFunctional (deriv u 0) (deriv v 0)
  have within (z : ℂ) (bound : ‖z‖≤4) : (δ:ℂ)*z ∈ ball 0 r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
    have h := mul_le_mul_of_nonneg_left bound hδ.le
    linarith
  have verified (g : ℝ → ℂ) (sm : ContDiff ℝ ∞ g)
      (nn : ∀ t,0≤(deriv g t).re ∧ 0≤(deriv g t).im)
      (pos : ∀ t,0<(deriv g t).re+(deriv g t).im) (t : ℝ) (bound : ‖g t‖≤4) :
      ContDiffAt ℝ ∞ (piece g) t ∧ piece g t∈N ∧ deriv (piece g) t≠0 ∧ deriv (piece g) t∈C := by
    let z := (δ:ℂ)*g t
    have hz : z ∈ ball 0 r := within _ bound
    obtain ⟨hin,hd,_,hc₁,hc₂⟩ := hdata z hz
    have dg := (sm.differentiable (by simp) t).hasDerivAt.const_mul (δ:ℂ)
    have fn := hd.comp_hasDerivAt t dg
    have deq : deriv (piece g) t=crossingAxesLinear (deriv u z.re) (deriv v z.im) ((δ:ℂ)*deriv g t) := fn.deriv
    have ca : 0<l (deriv u z.re) := hc₁
    have cb : 0<l (deriv v z.im) := hc₂
    have cone : deriv (piece g) t∈C := by
      change 0<l (deriv (piece g) t)
      rw [deq]
      change 0<l (((δ:ℂ)*deriv g t).re • deriv u z.re + ((δ:ℂ)*deriv g t).im • deriv v z.im)
      rw [map_add,map_smul,map_smul]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
        sub_zero,add_zero,smul_eq_mul]
      obtain ⟨hx,hy⟩ := nn t
      have np : 0<(deriv g t).re ∨ 0<(deriv g t).im := by
        by_contra! h
        linarith [pos t,h.1,h.2]
      rcases np with xp|yp
      · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hδ xp) ca) (mul_nonneg (mul_nonneg hδ.le hy) cb.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hδ.le hx) ca.le) (mul_pos (mul_pos hδ yp) cb)
    have hcZ : ContDiff ℝ ∞ (fun s => (δ:ℂ)*g s) := contDiff_const.mul sm
    have hcF : ContDiffAt ℝ ∞ f z := hcd.contDiffAt (isOpen_ball.mem_nhds hz)
    have hsPiece : ContDiffAt ℝ ∞ (f ∘ (fun s : ℝ => (δ:ℂ)*g s)) t :=
      ContDiffAt.comp (g:=f) (f:=fun s : ℝ => (δ:ℂ)*g s) t hcF hcZ.contDiffAt
    refine ⟨hsPiece,hin,?_,cone⟩
    intro h0
    exact crossingTangentCone_missing_zero _ _ (h0 ▸ cone)
  have p₁ (t : ℝ) (h : t∈Icc (-1:ℝ) 2) := verified crossingRoundFirst crossingRoundFirst_smooth
    first_velocity_nonneg crossingRoundFirst_deriv_cone t (first_norm t h)
  have p₂ (t : ℝ) (h : t∈Icc (-1:ℝ) 2) := verified crossingRoundSecond crossingRoundSecond_smooth
    second_velocity_nonneg crossingRoundSecond_deriv_cone t (second_norm t h)
  have same {s t : ℂ} (hs : ‖s‖≤4) (ht : ‖t‖≤4) (h : f ((δ:ℂ)*s)=f ((δ:ℂ)*t)) : s=t := by
    have h' : e ((δ:ℂ)*s)=e ((δ:ℂ)*t) := (he _).trans (h.trans (he _).symm)
    exact mul_left_cancel₀ hδc (e.injOn (src (within _ hs)) (src (within _ ht)) h')
  refine ⟨⟨δ,hδ,piece crossingRoundFirst,piece crossingRoundSecond,?_,?_,?_,?_,
    fun t h => (p₁ t h).1,fun t h => (p₂ t h).1,fun t h => (p₁ t h).2.1,fun t h => (p₂ t h).2.1,
    fun t h => (p₁ t h).2.2.1,fun t h => (p₂ t h).2.2.1,fun t h => (p₁ t h).2.2.2,fun t h => (p₂ t h).2.2.2,
    fun s hs t ht h => crossingRoundFirst_injective (same (first_norm _ hs) (first_norm _ ht) h),
    fun s hs t ht h => crossingRoundSecond_injective (same (second_norm _ hs) (second_norm _ ht) h),?_⟩,hδup,fun _=>rfl,fun _=>rfl⟩
  · intro t ht
    simp only [piece,f,crossingRoundFirst_left ht,← Complex.ofReal_mul,crossingCoordinateMap_real]
  · intro t ht
    simp only [piece,f,crossingRoundFirst_right ht,← mul_assoc,← Complex.ofReal_mul,crossingCoordinateMap_imaginary hcross]
  · intro t ht
    simp only [piece,f,crossingRoundSecond_left ht,← mul_assoc,← Complex.ofReal_mul,crossingCoordinateMap_imaginary hcross]
  · intro t ht
    simp only [piece,f,crossingRoundSecond_right ht,← Complex.ofReal_mul,crossingCoordinateMap_real]
  · apply Set.disjoint_left.mpr
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,heq⟩
    have h := same (first_norm s hs) (second_norm t ht) heq.symm
    exact Set.disjoint_left.mp crossingRound_disjoint ⟨s,rfl⟩ ⟨t,h.symm⟩

private theorem arm_lt_two {s : ℝ} (hs : s<2) : crossingArm s<2 := by
  by_cases hp : 0≤ s
  · exact (mul_le_of_le_one_right hp (Real.smoothTransition.le_one s)).trans_lt hs
  · rw [crossingArm_of_nonpos (le_of_lt (lt_of_not_ge hp))]; norm_num

private theorem strict_components (t : ℝ) (h : t∈Ioo (-1:ℝ) 2) :
    |(crossingRoundFirst t).re|<2 ∧ |(crossingRoundFirst t).im|<2 ∧
    |(crossingRoundSecond t).re|<2 ∧ |(crossingRoundSecond t).im|<2 := by
  have h₁ : ∀ x : ℝ,x∈Ioo (-1:ℝ) 2 → |(crossingRoundFirst x).re|<2 ∧ |(crossingRoundFirst x).im|<2 := by
    intro x hx
    have a := arm_lt_two (show 1-x<2 by linarith [hx.1])
    have b := arm_lt_two hx.2
    simpa [crossingRoundFirst,abs_of_nonneg (crossingArm_nonneg x),abs_of_nonneg (crossingArm_nonneg (1-x))] using And.intro a b
  obtain ⟨a,b⟩ := h₁ t h
  obtain ⟨c,d⟩ := h₁ (1-t) ⟨by linarith [h.2],by linarith [h.1]⟩
  exact ⟨a,b,by simpa [crossingRoundSecond] using c,by simpa [crossingRoundSecond] using d⟩

/-- Once a simultaneous straightening disk is fixed, the smoothing can be chosen within
an independently prescribed smaller neighborhood. Its open branches avoid every retained
point of either original germ up to the radius of the ORIGINAL straightening disk. -/
theorem transverse_resolution_avoids_retained_germs {u v : ℝ → ℂ} {U V : Set ℝ}
    (ou : IsOpen U) (ov : IsOpen V) (zu : (0:ℝ)∈U) (zv : (0:ℝ)∈V)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v V)
    (N : Set ℂ) (hN : N ∈ 𝓝 (u 0)) (hcross : u 0=v 0)
    (transverse : crossingDeterminant (deriv u 0) (deriv v 0)≠0)
    {r : ℝ} (hr : 0<r) (injective : InjOn (crossingCoordinateMap u v) (ball 0 r))
    (upper : ℝ) (hupp : 0<upper) :
    ∃ R : LocalOrientedCrossingResolution u v N,R.scale<upper ∧
      ∀ t∈Ioo (-1:ℝ) 2,∀ s,2*R.scale≤|s| → |s|<r →
        R.first t≠u s ∧ R.first t≠v s ∧ R.second t≠u s ∧ R.second t≠v s := by
  obtain ⟨R,small,ff,ss⟩ := explicit_resolution ou ov zu zv hu hv N hN hcross transverse
    (min upper (r/8)) (lt_min hupp (by positivity))
  let δ := R.scale
  have pos : 0<δ := R.scale_pos
  have cut : δ<r/8 := small.trans_le (min_le_right _ _)
  refine ⟨R,small.trans_le (min_le_left _ _),?_⟩
  intro t ht s far near
  have cc : t∈Icc (-1:ℝ) 2 := ⟨ht.1.le,ht.2.le⟩
  have hreal : (s:ℂ)∈ball 0 r := by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] using near
  have himag : (s:ℂ)*Complex.I∈ball 0 r := by simpa [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs] using near
  have keep (z : ℂ) (hb : ‖z‖≤4) (x : |z.re|<2) (y : |z.im|<2) :
      crossingCoordinateMap u v ((δ:ℂ)*z)≠u s ∧ crossingCoordinateMap u v ((δ:ℂ)*z)≠v s := by
    have b : (δ:ℂ)*z∈ball 0 r := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le]
      nlinarith [mul_nonneg pos.le (sub_nonneg.mpr hb)]
    constructor
    · intro eq
      rw [←crossingCoordinateMap_real u v s] at eq
      have par := congrArg Complex.re (injective b hreal eq)
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at par
      have hx := congrArg abs par
      rw [abs_mul,abs_of_pos pos] at hx
      nlinarith [mul_pos pos (sub_pos.mpr x)]
    · intro eq
      rw [←crossingCoordinateMap_imaginary hcross s] at eq
      have par := congrArg Complex.im (injective b himag eq)
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero] at par
      have hx := congrArg abs par
      rw [abs_mul,abs_of_pos pos] at hx
      nlinarith [mul_pos pos (sub_pos.mpr y)]
  obtain ⟨a,b,c,d⟩ := strict_components t ht
  rw [ff,ss]
  exact ⟨(keep _ (first_norm t cc) a b).1,(keep _ (first_norm t cc) a b).2,keep _ (second_norm t cc) c d⟩

end TwoAxisHelicoid.Paper.CrossingAvoidance
