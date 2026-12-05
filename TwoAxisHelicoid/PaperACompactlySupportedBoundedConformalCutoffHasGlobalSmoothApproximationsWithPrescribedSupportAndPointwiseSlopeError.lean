import TwoAxisHelicoid.PaperOnEveryCompactConformalParameterSetMollificationKeepsTheEntireContinuousPointwiseSlopeBoundWithinAnyPrescribedError
import Mathlib.Topology.MetricSpace.Thickening
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal Pointwise

/-- Smooth bounded cutoffs in a physical conformal coordinate can be obtained
with simultaneous support control, uniform approximation, and any prescribed
positive continuous error in the pointwise gradient estimate. -/
theorem smooth_a_compactly_supported_unit_cutoff_inside_an_open_window_with_a_prescribed_pointwise_slope_error
    {f : ℂ → ℝ} (cf : Continuous f) (compact : HasCompactSupport f) (val : ∀ z, f z ∈ Icc 0 1)
    {U : Set ℂ} (uo : IsOpen U) (support : tsupport f ⊆ U)
    {L η : ℂ → ℝ} (cl : ContinuousOn L U) (ce : ContinuousOn η U)
    (nn : ∀ z ∈ U, 0 ≤ L z) (pos : ∀ z ∈ U, 0 < η z)
    (localBound : ∀ z ∈ U, ∀ ε > 0, ∃ r > 0, LipschitzOnWith (Real.toNNReal (L z+ε)) f (ball z r))
    {e : ℝ} (ep : 0 < e) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ z, g z ∈ Icc 0 1 ∧ dist (g z) (f z) ≤ e) ∧
      (∀ z ∈ U, ‖fderiv ℝ g z‖ ≤ L z + η z) := by
  obtain ⟨b,bp,inU⟩ := compact.isCompact.exists_cthickening_subset_open uo support
  let K := cthickening b (tsupport f)
  have ck : IsCompact K := compact.isCompact.cthickening
  by_cases emp : K.Nonempty
  · obtain ⟨p,pk,least⟩ := ck.exists_isMinOn emp (ce.mono inU)
    obtain ⟨a,ap,control⟩ := mollification_respects_a_continuous_local_slope_bound_uniformly_on_each_compact_set
      cf ck (cl.mono inU) (fun z hz=>nn z (inU hz)) (fun z hz=>localBound z (inU hz)) (pos p (inU pk))
    let big := cthickening 1 K
    have cb : IsCompact big := ck.cthickening
    obtain ⟨d,dp,small⟩ := Metric.uniformContinuousOn_iff.mp (cb.uniformContinuousOn_of_continuous cf.continuousOn) e ep
    let r := min (min a b) (min d 1)/2
    have rr : 0 < min (min a b) (min d 1) := lt_min (lt_min ap bp) (lt_min dp zero_lt_one)
    have rp : 0 < r := half_pos rr
    have ra : r < a := (half_lt_self rr).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have rb : r < b := (half_lt_self rr).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have rd : r < d := (half_lt_self rr).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have r1 : r < 1 := (half_lt_self rr).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let φ : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
    let g := φ.normed volume ⋆[lsmul ℝ ℝ,volume] f
    have supp : tsupport g ⊆ K := by
      apply closure_minimal _ isClosed_cthickening
      intro x hx
      obtain ⟨v,vf,t,wt,rfl⟩ := (support_convolution_subset_swap (lsmul ℝ ℝ) hx)
      have vmem : v ∈ tsupport f := subset_closure vf
      rw [φ.support_normed_eq,mem_ball_zero_iff] at wt
      exact mem_cthickening_of_dist_le _ _ b _ vmem (by simpa using wt.le.trans rb.le)
    have smooth : ContDiff ℝ ∞ g := φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed cf.locallyIntegrable
    refine ⟨g,smooth,ck.of_isClosed_subset (isClosed_tsupport g) supp,supp.trans inU,?_,?_⟩
    · intro z
      have integr : Integrable (fun t:ℂ => φ.normed volume t * f (z-t)) :=
        (φ.hasCompactSupport_normed (μ:=volume)).convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
          ((φ.continuous_normed (μ:=volume)).locallyIntegrable (μ:=volume)) cf z
      constructor
      · change (∫ t:ℂ,φ.normed volume t * f (z-t)) ∈ Icc 0 1
        exact ⟨integral_nonneg (fun t=>mul_nonneg (φ.nonneg_normed t) (val _).1),
          (integral_mono integr (φ.integrable_normed (μ:=volume)) (fun t=>
            (mul_le_mul_of_nonneg_left (val (z-t)).2 (φ.nonneg_normed t)).trans_eq (mul_one _))).trans_eq φ.integral_normed⟩
      · by_cases hz : z ∈ K
        · apply φ.dist_normed_convolution_le cf.aestronglyMeasurable
          intro t ht
          have distSmall : dist t z < r := ht
          have tmem : t ∈ big := mem_cthickening_of_dist_le _ _ 1 K hz (distSmall.trans r1).le
          exact (small _ tmem _ (self_subset_cthickening _ hz) (distSmall.trans rd)).le
        · have offg : z ∉ tsupport g := fun h=>hz (supp h)
          have offf : z ∉ tsupport f := fun h=>hz (self_subset_cthickening _ h)
          rw [image_eq_zero_of_notMem_tsupport offg,image_eq_zero_of_notMem_tsupport offf,dist_self]
          exact ep.le
    · intro z zu
      by_cases hz : z ∈ K
      · exact (control φ ra z hz).trans (add_le_add_right (least hz) _)
      · have off : z ∉ tsupport g := fun h=>hz (supp h)
        rw [fderiv_of_notMem_tsupport ℝ off,norm_zero]
        exact add_nonneg (nn z zu) (pos z zu).le
  · have ff : f = fun _=>0 := by
      funext z
      exact image_eq_zero_of_notMem_tsupport (fun h=>emp ⟨z,self_subset_cthickening _ h⟩)
    refine ⟨fun _=>0,contDiff_const,?_,?_,?_,?_⟩
    · simpa only [←ff] using compact
    · simpa only [←ff] using support
    · intro z
      simp [ff,ep.le]
    · intro z zu
      simpa using add_nonneg (nn z zu) (pos z zu).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_a_compactly_supported_unit_cutoff_inside_an_open_window_with_a_prescribed_pointwise_slope_error
