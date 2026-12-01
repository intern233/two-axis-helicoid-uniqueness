/- Local adaptation under Apache-2.0 from qinz1yang/differential-geometry
commit 13c41a632efb8fbf93101c8a20f2a9214ab33240. Imports relocated;
autoImplicit=false explicit. See SOURCE_MAP.json and MODIFICATIONS.md. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Equation.MetricSpray

import TwoAxisHelicoid.PlateauOperatorInstances

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped TwoAxisHelicoid.PlateauOperators


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.MetricKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ContinuousDualEquiv E] [FiniteDimensional ℝ E]

noncomputable local instance two_axis_helicoidCompatSprayDualNormedGroup :
    NormedAddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance two_axis_helicoidCompatSprayDualNormedSpace :
    NormedSpace Real (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance two_axis_helicoidCompatSprayBilinNormedGroup :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance two_axis_helicoidCompatSprayBilinNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance two_axis_helicoidCompatSprayEndoNormedGroup :
    NormedAddCommGroup (E →L[Real] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance two_axis_helicoidCompatSprayEndoNormedSpace :
    NormedSpace Real (E →L[Real] E) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance two_axis_helicoidCompatSprayVecBilinNormedGroup :
    NormedAddCommGroup (E →L[Real] E →L[Real] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance two_axis_helicoidCompatSprayVecBilinNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] E) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance two_axis_helicoidCompatSprayTriNormedGroup :
    NormedAddCommGroup (E →L[Real] E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance two_axis_helicoidCompatSprayTriNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace


theorem raisedKoszulOp_contDiffOn
    {n : WithTop ℕ∞} {U : Set E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ n g U) (hD : ContDiffOn ℝ n D U)
    (hco : ∀ x ∈ U, IsCoercive (g x)) :
    ContDiffOn ℝ n (fun x => raisedKoszulOp (g x) (D x)) U := by
  let gram : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
      (ContinuousDualEquiv.equiv (E := E)).symm.toContinuousLinearMap
  let riesz : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E)
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
        (ContinuousDualEquiv.equiv (E := E)).symm.toContinuousLinearMap)).comp
      koszulCovCLM
  let post : (E →L[ℝ] E) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).comp
      (ContinuousLinearMap.compL ℝ E E E)
  have hunit : ∀ x ∈ U, IsUnit (gram (g x)) := by
    intro x hx
    let eB : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearEquiv.ofBijective (g x)
        (LinearMap.ker_eq_bot.mpr (hco x hx).bilin_injective)
        (LinearMap.range_eq_top.mpr (CoerciveBilinInverse.surjective (hco x hx)))
    let e : E ≃L[ℝ] E := eB.trans (ContinuousDualEquiv.equiv (E := E)).symm
    exact ⟨e.toUnit, rfl⟩
  have hgram : ContDiffOn ℝ n (fun x => gram (g x)) U :=
    gram.contDiff.comp_contDiffOn hg
  have hinv : ContDiffOn ℝ n (fun x => Ring.inverse (gram (g x))) U :=
    (DifferentialGeometry.Analysis.contDiffOn_ringInverse
      (R := E →L[ℝ] E) (𝕜 := ℝ) n).comp hgram hunit
  have hriesz : ContDiffOn ℝ n (fun x => riesz (D x)) U :=
    riesz.contDiff.comp_contDiffOn hD
  change ContDiffOn ℝ n (fun x => post (Ring.inverse (gram (g x))) (riesz (D x))) U
  exact post.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hinv hriesz

theorem raisedOp_contDiffOn_succ
    {n : WithTop ℕ∞} {U : Set E} (hU : IsOpen U)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ (n + 1) g U)
    (hco : ∀ x ∈ U, IsCoercive (g x)) :
    ContDiffOn ℝ n (fun x => raisedKoszulOp (g x) (fderiv ℝ g x)) U := by
  exact raisedKoszulOp_contDiffOn
    (hg.of_le (le_add_of_nonneg_right zero_le_one))
    (hg.fderiv_of_isOpen hU le_rfl) hco

theorem metricSpray_contDiffOn_succ
    {n : WithTop ℕ∞} {U : Set E} (hU : IsOpen U)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ (n + 1) g U)
    (hco : ∀ x ∈ U, IsCoercive (g x)) :
    ContDiffOn ℝ n (metricSpray g) (U ×ˢ Set.univ) := by
  have hR := raisedOp_contDiffOn_succ hU hg hco
  have hdiag : ContDiffOn ℝ n
      (fun z : E × E => raisedKoszulOp (g z.1) (fderiv ℝ g z.1) z.2 z.2)
      (U ×ˢ Set.univ) :=
    ((hR.comp contDiffOn_fst (fun z hz => hz.1)).clm_apply
      contDiffOn_snd).clm_apply contDiffOn_snd
  exact contDiffOn_snd.prodMk hdiag.neg

end DifferentialGeometry.MetricKoszul
