import TwoAxisHelicoid.MinimalBallDiskPackage

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology
open scoped RealInnerProductSpace ContDiff Manifold

/-- Actual transversality to a sphere is preserved by a positive ambient
dilation, using the differential of the same immersion. -/
theorem positive_dilation_transverse_at
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    {a : ℝ} (ap : 0<a) (q c : M)
    (transverse : ∃ b : M, q∈(chartAt ℂ b).source ∧ ∃ v : ℂ,
      ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
        coordinateToEuclidean (Y c)-coordinateToEuclidean (Y q)⟫≠0) :
    ∃ b : M, q∈(chartAt ℂ b).source ∧ ∃ v : ℂ,
      ⟪coordinateToEuclidean (fderiv ℝ ((fun p => a•Y p) ∘ (chartAt ℂ b).symm)
        ((chartAt ℂ b) q) v),a•coordinateToEuclidean (Y c)-a•coordinateToEuclidean (Y q)⟫≠0 := by
  obtain ⟨b,qb,v,nonzero⟩ := transverse
  refine ⟨b,qb,v,?_⟩
  have diff := ((regular b _ ((chartAt ℂ b).map_source qb)).1.differentiableAt (by simp))
  have derivative : fderiv ℝ ((fun p => a•Y p) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q)=
      a•fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) :=
    (diff.hasFDerivAt.const_smul a).fderiv
  rw [derivative,_root_.smul_apply,map_smul,← smul_sub,real_inner_smul_left,real_inner_smul_right]
  exact mul_ne_zero ap.ne' (mul_ne_zero ap.ne' nonzero)

/-- Every field of the actual geometric disk package survives positive
spatial dilation. No independent disk or curvature assumption is added. -/
theorem ThinSlabVerticalDisk.positive_dilation
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β) {a : ℝ} (ap : 0<a) :
    ThinSlabVerticalDisk M (fun q => a•Y q) V (a*r) β := by
  have reg (q : M) : RegularImmersionChart (fun p => a•Y p) (chartAt ℂ q) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (d.regular q) ap 0
  have min (q : M) : coordinateMeanCurvature ((fun p => a•Y p) ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q) q)=0 := by
    simpa only [Function.comp_def,sub_zero] using
      coordinate_minimal_dilation_translation ap.ne' 0 (d.minimal q)
  have norm_eq (q : M) : ‖coordinateToEuclidean (a•Y q)‖=a*‖coordinateToEuclidean (Y q)‖ := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
  refine ⟨mul_pos ap d.r_pos,d.β₀_pos,?_,reg,min,d.openV,?_,?_,?_,d.closedDisk,?_⟩
  · exact (Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp d.closedEmbedding
  · intro q hq
    have h := d.mapsTo hq
    rw [mem_ball_zero_iff] at h ⊢
    change ‖coordinateToEuclidean (Y q)‖<2*r at h
    change ‖coordinateToEuclidean (a•Y q)‖<2*(a*r)
    rw [norm_eq]
    nlinarith [mul_lt_mul_of_pos_left h ap]
  · intro q hq
    have h := d.frontierOnSphere q hq
    rw [mem_sphere_zero_iff_norm] at h ⊢
    change ‖coordinateToEuclidean (Y q)‖=2*r at h
    change ‖coordinateToEuclidean (a•Y q)‖=2*(a*r)
    rw [norm_eq,h]
    ring
  · intro q hq
    obtain ⟨b,qb,v,nonzero⟩ := d.transverse q hq
    refine ⟨b,qb,v,?_⟩
    have diff := ((d.regular b _ ((chartAt ℂ b).map_source qb)).1.differentiableAt (by simp))
    have derivative : fderiv ℝ ((fun p => a•Y p) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q)=
        a•fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) :=
      (diff.hasFDerivAt.const_smul a).fderiv
    change ⟪coordinateToEuclidean (fderiv ℝ ((fun p => a•Y p) ∘ (chartAt ℂ b).symm)
      ((chartAt ℂ b) q) v),-coordinateToEuclidean (a•Y q)⟫≠0
    rw [derivative,_root_.smul_apply,map_smul,map_smul,← smul_neg,
      real_inner_smul_left,real_inner_smul_right]
    exact mul_ne_zero ap.ne' (mul_ne_zero ap.ne' nonzero)
  · intro q hq
    have h := d.slab q hq
    change |a*Y q 2|≤β*(a*r)
    rw [abs_mul,abs_of_pos ap]
    nlinarith [mul_le_mul_of_nonneg_left h ap.le]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.positive_dilation_transverse_at
#print axioms TwoAxisHelicoid.ThinSlabVerticalDisk.positive_dilation
