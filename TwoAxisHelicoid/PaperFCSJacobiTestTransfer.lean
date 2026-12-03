import TwoAxisHelicoid.PaperFCSGroundStateEnergy
import TwoAxisHelicoid.ConformalChartIntrinsicStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- Coordinate identification for the original ordinary planar stability
tests; the potential can be any function. -/
theorem fcs_plane_stability_test {U : Set ℂ} {V : ℂ→ℝ}
    (old : ∀ v : ℝ×ℝ→ℝ,ContDiff ℝ ∞ v → HasCompactSupport v → tsupport (scalarComplexLift v)⊆U →
      0≤planarQuadraticEnergy (fun p => V (planeComplex p)) v)
    {f : ℂ→ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (sub : tsupport f⊆U) :
    0≤∫ z, planeGradientSq f z - V z*(f z)^2 := by
  let v := f ∘ Complex.equivRealProdCLM.symm
  have sv : ContDiff ℝ ∞ v := sf.comp Complex.equivRealProdCLM.symm.contDiff
  have cv : HasCompactSupport v := cf.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have lift : scalarComplexLift v=f := by
    funext z
    change f (Complex.equivRealProdCLM.symm (z.re,z.im))=f z
    congr 1
  have derivative (z : ℂ) : fderiv ℝ f z=(fderiv ℝ v (z.re,z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap := by
    rw [←lift]
    exact (((sv.differentiable (by simp)) (z.re,z.im)).hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv
  let P := fun p : ℝ×ℝ => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-V (planeComplex p)*(v p)^2
  have eq (z : ℂ) : planeGradientSq f z - V z*(f z)^2=P (Complex.measurableEquivRealProd z) := by
    have coord : planeComplex (z.re,z.im)=z := by simp only [planeComplex,mul_comm I,Complex.re_add_im]
    have zz : f z=v (z.re,z.im) := by rw [←lift];rfl
    simp only [P,planeGradientSq,planePartial,derivative,ContinuousLinearMap.comp_apply,
      Complex.measurableEquivRealProd_apply,coord,zz]
    rfl
  simp_rw [eq]
  rw [Complex.volume_preserving_equiv_real_prod.integral_comp' P]
  exact old v sv cv (by rw [lift];exact sub)

set_option maxHeartbeats 1000000 in
/-- On a chart the original Jacobi stability transfers to any locally
continuous potential J with -V ≤ J. This also proves integrability for
potentials only given on the interior. -/
theorem fcs_transfer_smaller_potential_of_complex_tests {U : Set ℂ} (ou : IsOpen U) {V J : ℂ→ℝ}
    (cv : ContinuousOn V U) (cj : ContinuousOn J U) (ordered : ∀ z∈U,-V z≤J z)
    (old : ∀ v : ℂ→ℝ,ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v⊆U →
      0≤∫ z,planeGradientSq v z-V z*(v z)^2)
    {f : ℂ→ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (sub : tsupport f⊆U) :
    0≤∫ z, planeGradientSq f z+J z*(f z)^2 := by
  have integrable (P : ℂ→ℝ) (cp : ContinuousOn P U) : Integrable (fun z => P z*(f z)^2) := by
    have off (z : ℂ) (hz : z∉tsupport f) : P z*(f z)^2=0 := by simp [image_eq_zero_of_notMem_tsupport hz]
    have global : Continuous (fun z => P z*(f z)^2) := continuous_iff_continuousAt.mpr fun z => by
      by_cases hz : z∈tsupport f
      · exact (cp.continuousAt (ou.mem_nhds (sub hz))).mul (sf.continuous.continuousAt.pow 2)
      · exact continuousAt_const.congr_of_eventuallyEq
          (mem_of_superset ((isClosed_tsupport f).isOpen_compl.mem_nhds hz) (fun w mem => off w mem))
    exact global.integrable_of_hasCompactSupport (HasCompactSupport.intro cf off)
  have intG : Integrable (planeGradientSq f) := by
    have term (v : ℂ) : Integrable (fun z => (planePartial v f z)^2) := by
      have c : Continuous (planePartial v f) :=
        (sf.continuous_fderiv (by simp)).clm_apply continuous_const
      have supp : HasCompactSupport (fun z => (planePartial v f z)^2) :=
        HasCompactSupport.intro cf (fun z hz => by simp [planePartial,fderiv_of_notMem_tsupport ℝ hz])
      exact (c.pow 2).integrable_of_hasCompactSupport supp
    exact (term 1).add (term I)
  apply (old f sf cf sub).trans
  apply integral_mono (intG.sub (integrable V cv)) (intG.add (integrable J cj))
  intro z
  change planeGradientSq f z-V z*(f z)^2 ≤ planeGradientSq f z+J z*(f z)^2
  by_cases hz : z∈U
  · have bound := mul_le_mul_of_nonneg_right (ordered z hz) (sq_nonneg (f z))
    linarith
  · have off := image_eq_zero_of_notMem_tsupport (fun m => hz (sub m))
    simp [off]

/-- The same comparison in the repository's original real product coordinates. -/
theorem fcs_transfer_smaller_potential {U : Set ℂ} (ou : IsOpen U) {V J : ℂ→ℝ}
    (cv : ContinuousOn V U) (cj : ContinuousOn J U) (ordered : ∀ z∈U,-V z≤J z)
    (old : ∀ v : ℝ×ℝ→ℝ,ContDiff ℝ ∞ v → HasCompactSupport v → tsupport (scalarComplexLift v)⊆U →
      0≤planarQuadraticEnergy (fun p => V (planeComplex p)) v)
    {f : ℂ→ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (sub : tsupport f⊆U) :
    0≤∫ z, planeGradientSq f z+J z*(f z)^2 :=
  fcs_transfer_smaller_potential_of_complex_tests ou cv cj ordered (fun _ sv cs supp =>
    fcs_plane_stability_test old sv cs supp) sf cf sub

end TwoAxisHelicoid.Paper
