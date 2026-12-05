import TwoAxisHelicoid.PaperGivenRhombicCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped ComplexConjugate Topology
/-- A disk chosen strictly inside the affine covering chart separates the
two physical reflection loci before any division by the puncture coordinate. -/
theorem near_the_marked_rhombic_origin_the_two_fixed_loci_are_precisely_the_real_and_imaginary_diameters
    {t:ℝ}(ht:0<t):
    ∃r:ℝ,0<r ∧ ∀z∈ball (0:ℂ) r,
    (rhombicHorizontalReflection ht (periodTorusProjection (rhombicPeriodPair t ht) z)=periodTorusProjection (rhombicPeriodPair t ht) z ↔ z.im=0) ∧
    (rhombicVerticalReflection ht (periodTorusProjection (rhombicPeriodPair t ht) z)=periodTorusProjection (rhombicPeriodPair t ht) z ↔ z.re=0):=by
  let L:=rhombicPeriodPair t ht
  obtain ⟨e,h0,proj⟩:=periodTorusProjection_isLocalHomeomorph L 0
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (e.open_source.mem_nhds h0)
  refine ⟨r,rp,?_⟩
  intro z hz
  have one:conj z∈ball (0:ℂ) r:=by simpa only [mem_ball_zero_iff,norm_conj] using hz
  have two:-conj z∈ball (0:ℂ) r:=by simpa only [mem_ball_zero_iff,norm_neg,norm_conj] using hz
  have eq {w:ℂ}(hw:w∈ball (0:ℂ) r):(periodTorusProjection L w=periodTorusProjection L z) ↔ w=z:=by
    rw [proj]
    exact ⟨fun h=>e.injOn (sub hw) (sub hz) h,congrArg e⟩
  rw [rhombicHorizontalReflection_projection,rhombicVerticalReflection_projection,eq one,eq two]
  constructor
  · constructor
    · intro h
      have h':=congrArg Complex.im h
      simp only [conj_im] at h'
      linarith
    · intro h
      exact Complex.ext (by simp) (by simp [h])
  · constructor
    · intro h
      have h':=congrArg Complex.re h
      simp only [neg_re,conj_re] at h'
      linarith
    · intro h
      exact Complex.ext (by simp [h]) (by simp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_the_marked_rhombic_origin_the_two_fixed_loci_are_precisely_the_real_and_imaginary_diameters
