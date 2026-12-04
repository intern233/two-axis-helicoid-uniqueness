import TwoAxisHelicoid.PaperExteriorZeroWindingLog
import TwoAxisHelicoid.PaperGaussPhaseOfPhysicalTangent
import TwoAxisHelicoid.PaperLevelTangentWinding

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric Bornology
open scoped Topology ContDiff

/-- In an actual exterior complex height coordinate the Gauss map has
one holomorphic logarithm on the whole end. Escape in a bounded slab
comes from properness of the original embedded surface. -/
theorem measured_exterior_height_coordinate_has_gauss_log {M : Set E3}
    (raw : IsEmbeddedMinimalPuncturedTorus M) {j : ℂ→M} {g : ℂ→ℂ}
    (esc : Tendsto j (cobounded ℂ) (cocompact M))
    {U : Set ℂ} (cofinal : U∈cobounded ℂ) (inj : InjOn j U) :
    let X := fun z => WithLp.ofLp (j z:E3)
    (∀ᶠ w : ℂ in cobounded ℂ, X w 2=w.re ∧ ContDiffAt ℝ 1 X w ∧
      AnalyticAt ℂ g w ∧ g w≠0 ∧ HasFDerivAt X (nullRealDerivative (weierstrassTriple (g w) 1)) w) →
    ∃ L : ℂ→ℂ,∀ᶠ w : ℂ in cobounded ℂ,AnalyticAt ℂ L w ∧ g w=exp (L w) := by
  intro X data
  let π₀ := spatialGraphProjection 0 1
  let P : ℂ→ℂ := π₀ ∘ X
  obtain ⟨b,_,all⟩ := hasBasis_cobounded_norm.mem_iff.mp (data.and cofinal)
  let R := max b 1
  have rp : 0≤R := zero_le_one.trans (le_max_right _ _)
  have info {w : ℂ} (h : R≤‖w‖) := all ((le_max_left b 1).trans h)
  have smooth (w : ℂ) (h : R≤‖w‖) : ContDiffAt ℝ 1 P w :=
    π₀.contDiff.contDiffAt.comp w (info h).1.2.1
  have phase (w : ℂ) (h : R≤‖w‖) := actual_height_level_gauss_phase (info h).1.2.2.2.1 (info h).1.2.2.2.2
  have regular (w : ℂ) (h : R≤‖w‖) : fderiv ℝ P w I≠0 := by
    obtain ⟨c,pos,eq⟩ := phase w h
    rw [show fderiv ℝ P w I=c • ((-I)*g w) from eq]
    exact smul_ne_zero pos.ne' (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (info h).1.2.2.2.1)
  have apart (z w : ℂ) (hz : R≤‖z‖) (hw : R≤‖w‖) (same : z.re=w.re) (ne : z≠w) : P z≠P w := by
    intro eq
    have h0 : X z 0=X w 0 := congrArg Complex.re eq
    have h1 : X z 1=X w 1 := congrArg Complex.im eq
    have h2 := (info hz).1.1.trans (same.trans (info hw).1.1.symm)
    apply ne (inj (info hz).2 (info hw).2 ?_)
    apply Subtype.ext
    apply surfaceCartesianEquiv.injective
    funext i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2
  have slab (A B : ℝ) : ∃ L : ℝ,∀ w : ℂ,L<‖w‖ → |w.re|≤A → B<‖P w‖ := by
    have ev : ∀ᶠ w : ℂ in cobounded ℂ,|w.re|≤A → B<‖P w‖ := by
      filter_upwards [data,esc.eventually (raw_slab_escapes_horizontal_radius raw A B)] with w hx far
      intro small
      exact far (show |X w 2|≤A by rw [hx.1]; exact small)
    obtain ⟨L,_,large⟩ := hasBasis_cobounded_norm.mem_iff.mp ev
    exact ⟨L,fun w h => large h.le⟩
  obtain ⟨B,_,wind⟩ := height_level_tangent_winding_zero rp smooth regular apart slab
  apply exterior_holomorphic_log_of_winding_zero (data.mono fun _ h=>⟨h.2.2.1,h.2.2.2.1⟩)
  refine ⟨max B R,?_⟩
  intro r hr
  have rh : R≤r := (le_max_right B R).trans hr
  have rz {a : OrientationCircle} : R≤‖r • orientationRay a‖ := by
    simpa [norm_smul,Real.norm_of_nonneg (rp.trans rh)] using rh
  have dir (a : OrientationCircle) : planeOrientationDirection (fderiv ℝ P (r • orientationRay a) I)=
      planeOrientationDirection (-I)+planeOrientationDirection (g (r • orientationRay a)) := by
    let z := r • orientationRay a
    obtain ⟨c,hc,e⟩ := phase z rz
    have n := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (info (w:=z) rz).1.2.2.2.1
    change planeOrientationDirection (fderiv ℝ P z I)=_
    rw [show fderiv ℝ P z I=c • ((-I)*g z) from e]
    conv_lhs => rw [←planeOrientationDirection_reconstruct n,smul_smul]
    rw [planeOrientationDirection_scaled_ray (mul_pos hc (norm_pos_iff.mpr n)),
      planeOrientationDirection_mul (neg_ne_zero.mpr I_ne_zero) (info (w:=z) rz).1.2.2.2.1]
  have D := (wind r ((le_max_left _ _).trans hr)).sub (orientationCircle_degree_const (planeOrientationDirection (-I)))
  simpa only [dir,add_sub_cancel_left,sub_zero] using D

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.measured_exterior_height_coordinate_has_gauss_log
