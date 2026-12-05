import TwoAxisHelicoid.PaperTheNormOfTheConjugateHeightDifferentialOnAnyGenuineConformalLeafPatchIsControlledByTheDifferentialOfHeightInThatSamePatchRegardlessOfItsOrientation
import TwoAxisHelicoid.PaperEmbeddedDiskSmoothPhysicalLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- The slope estimate for the same physical conjugate on a smooth local patch of an actual embedded harmonic disk is intrinsic to that patch. The lift to the global conformal parameter and its differentiability follow from embeddedness and immersion. -/
theorem in_every_genuine_local_regular_conformal_patch_on_an_embedded_harmonic_disk_the_physical_conjugate_gradient_is_bounded_by_the_same_local_height_gradient
    (Z:ℂ→E3)(F:ℂ→ℂ)(h φ:E3→ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
       (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀w∈complexUnitDisk,(F w).re=h (Z w) ∧ (F w).im=φ (Z w))
    (X:ℂ→E3){z:ℂ}(sx:ContDiffAt ℝ ∞ X z)(near:∀ᶠ u in 𝓝 z,X u∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (cf:inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)(inj:Injective (fderiv ℝ X z)):
    DifferentiableAt ℝ (φ ∘ X) z ∧ ‖fderiv ℝ (φ ∘ X) z‖≤‖fderiv ℝ (h ∘ X) z‖:=by
  classical
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let A:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let u(w:ℂ):complexUnitDisk:=invFun A (X w)
  let g(w:ℂ):ℂ:=(u w:ℂ)
  have maps:A ∘ u=ᶠ[𝓝 z] X:=near.mono (fun _ ok=>invFun_eq ok)
  have cu:ContinuousAt u z:=emb.isInducing.continuousAt_iff.mpr (sx.continuousAt.congr maps.symm)
  have cg:ContinuousAt g z:=continuous_subtype_val.continuousAt.comp cu
  have gu(w:ℂ):g w∈complexUnitDisk:=(u w).property
  have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) (g z):=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ (gu z)).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have smoothZ:ContDiffAt ℝ ∞ Z (g z):=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp (g z) xs using 1
    exact (funext (fun w=>surfaceEuclidean_toCartesian (Z w))).symm
  have smG:ContDiffAt ℝ ∞ g z:=contDiffAt_of_comp_immersion smoothZ (geo _ (gu z)).2.2 cg (sx.congr_of_eventuallyEq (show Z ∘ g=ᶠ[𝓝 z] X from maps))
  obtain ⟨grad,norms⟩:=on_any_genuine_change_of_conformal_leaf_parameters_the_absolute_directional_derivative_of_the_same_conjugate_is_bounded_by_the_norm_of_the_local_height_gradient Z X g F (smG.differentiableAt (by simp)) (smoothZ.differentiableAt (by simp)) maps (geo _ (gu z)).2.1 cf inj (an _ (gu z)).differentiableAt
  have er:(reCLM ∘ F ∘ g)=ᶠ[𝓝 z] h ∘ X:=by
    filter_upwards [maps] with w eq
    exact (rep _ (gu w)).1.trans (congrArg h eq)
  have ei:(imCLM ∘ F ∘ g)=ᶠ[𝓝 z] φ ∘ X:=by
    filter_upwards [maps] with w eq
    exact (rep _ (gu w)).2.trans (congrArg φ eq)
  refine ⟨grad.congr_of_eventuallyEq ei.symm,ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_⟩
  intro v
  rw [←ei.fderiv_eq,←er.fderiv_eq,Real.norm_eq_abs]
  exact norms v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_genuine_local_regular_conformal_patch_on_an_embedded_harmonic_disk_the_physical_conjugate_gradient_is_bounded_by_the_same_local_height_gradient
