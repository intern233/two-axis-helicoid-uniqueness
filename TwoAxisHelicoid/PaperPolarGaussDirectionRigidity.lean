import TwoAxisHelicoid.PaperPolarHeightTrackDerivative

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex

/-- On an embedded exterior in its actual complex height coordinate, a
higher pole cannot produce a genuinely mixed limiting derivative direction
on a sequence of unit Gauss values. The normalized leading derivative must
be on one of the two coordinate axes in the complex plane. -/
theorem polar_gauss_track_direction_is_axial {U : Set ℂ} (X : ℂ → Fin 3 → ℝ)
    (G : ℂ → ℂ) (exterior : ∀ᶠ z in 𝓝[≠] (0:ℂ), z⁻¹ ∈ U)
    (inj : InjOn X U) (height : ∀ z ∈ U, X z 2 = z.re)
    (data : ∀ z ∈ U, DifferentiableAt ℂ G z ∧
      HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z)
    (n : ℕ) {B : ℂ → ℂ} (unit : ContinuousAt B 0)
    (polar : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv G z⁻¹ = (z⁻¹)^(n+1)*B z)
    {w : ℕ → ℂ} {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝 0)) (nz : ∀ j, r j ≠ 0)
    {v : ℂ} (scaled : Tendsto (fun j => (r j : ℂ)*w j) atTop (𝓝 v))
    (hv : v ≠ 0) (phase : ∀ᶠ j in atTop, exp (G (w j)) = 1) :
    (v^(n+1)*B 0).re = 0 ∨ (v^(n+1)*B 0).im = 0 := by
  classical
  let d := v^(n+1)*B 0
  by_cases horizontal : d.re = 0
  · exact Or.inl horizontal
  right
  by_contra tilt
  let k := -d.im / d.re
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr tilt) horizontal
  have dir : (I/(d.re:ℂ))*v^(n+1)*B 0 = ⟨k,1⟩ := by
    rw [show I/(d.re:ℂ)*v^(n+1)*B 0 = (I*d)/(d.re:ℂ) by dsimp [d]; ring]
    apply Complex.ext
    · simp [k,Complex.div_ofReal_re]
    · simp [Complex.div_ofReal_im,horizontal]
  let a (j : ℕ) := d.re/(r j)^(n+1)
  let K := Icc (-(2*Real.pi)) (2*Real.pi)
  obtain ⟨η,hη,gap⟩ := actual_holomorphic_height_log_derivative_gap k hk
  have bad (j : ℕ) : ∃ t ∈ K, exp (G (w j)) ≠ 1 ∨ associateHeightTrack (w j) (a j) t ∉ U ∨
      η ≤ ‖((a j)⁻¹ • I)*deriv G (associateHeightTrack (w j) (a j) t) - ⟨k,1⟩‖ := by
    by_cases hp : exp (G (w j)) = 1
    swap
    · exact ⟨0,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,Or.inl hp⟩
    by_cases maps : MapsTo (associateHeightTrack (w j) (a j)) K U
    · obtain ⟨t,ht,far⟩ := gap X G (w j) (a j)
        (div_ne_zero horizontal (pow_ne_zero _ (nz j))) inj height maps hp data
      exact ⟨t,ht,Or.inr (Or.inr far)⟩
    · simp only [MapsTo,not_forall] at maps
      obtain ⟨t,ht,miss⟩ := maps
      exact ⟨t,ht,Or.inr (Or.inl miss)⟩
  choose t inK violates using bad
  obtain ⟨q,_,φ,mono,sub⟩ := isCompact_Icc.tendsto_subseq inK
  obtain ⟨punct,lim⟩ := polar_height_track_scaled_derivative n unit polar (a := d.re)
    (small.comp mono.tendsto_atTop) (Eventually.of_forall fun j => nz (φ j))
    (scaled.comp mono.tendsto_atTop) hv sub
  rw [dir] at lim
  have near := (Metric.tendsto_nhds.mp lim) η hη
  obtain ⟨j,hp,inside,close⟩ := ((mono.tendsto_atTop.eventually phase).and ((punct.eventually exterior).and near)).exists
  rcases violates (φ j) with notPhase|out|large
  · exact notPhase hp
  · apply out
    simpa only [inv_inv,a,Function.comp_apply] using inside
  · exact (not_lt_of_ge large) (by simpa only [dist_eq_norm,a,Function.comp_apply] using close)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.polar_gauss_track_direction_is_axial
