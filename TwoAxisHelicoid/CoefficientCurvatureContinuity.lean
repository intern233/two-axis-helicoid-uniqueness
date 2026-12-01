/- The determinant and curvature-jet helper proofs are adapted under
Apache-2.0 from qinz1yang/differential-geometry, commit
13c41a632efb8fbf93101c8a20f2a9214ab33240,
Geometry/Curvature/Coordinates/MetricJet/CoefficientField.lean.
The upstream private helpers are restated here as ordinary proved lemmas. -/
import TwoAxisHelicoid.PlanarMetricEnergy
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Coordinates.MetricJet.CoefficientSectional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Matrix Set Filter
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem positive_coefficientGram_determinant_ne_zero {b : E → E →L[ℝ] E →L[ℝ] ℝ} {w : E}
    (hpos : ∀ v : E, v ≠ 0 → 0 < b w v v) :
    (Matrix.of (coefficientGram b w)).det ≠ 0 := by
  intro hdet0
  obtain ⟨c, hc0, hcv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of (coefficientGram b w))).2 hdet0
  set v : E := ∑ i, c i • chartModelBasis E i with hv
  have hrow0 : ∀ i, (b w (chartModelBasis E i)) v = 0 := by
    intro i
    have h1 : (b w (chartModelBasis E i)) v =
        ∑ j, Matrix.of (coefficientGram b w) i j * c j := by
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      simp only [coefficientGram_apply, Matrix.of_apply]
    have h2 : (∑ j, Matrix.of (coefficientGram b w) i j * c j) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hcv i
    rw [h1, h2]
  have hinner : b w v v = 0 := by
    have hout : (b w) v = ∑ i, c i • ((b w) (chartModelBasis E i)) := by
      rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    calc b w v v = (∑ i, c i • ((b w) (chartModelBasis E i))) v := by rw [hout]
      _ = ∑ i, c i • ((b w (chartModelBasis E i)) v) := by
          rw [_root_.sum_apply]
          exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hrow0 i, smul_zero]
  have hvne : v ≠ 0 := by
    intro hv0
    apply hc0
    have hz : ∑ i, c i • chartModelBasis E i = 0 := hv.symm.trans hv0
    have hall := Fintype.linearIndependent_iff.1 (chartModelBasis E).linearIndependent c hz
    funext i
    exact hall i
  exact absurd hinner (ne_of_gt (hpos v hvne))

theorem curvature_jet_smooth_at {p₀ : MatJet E (Module.finrank ℝ E)}
    (hp₀ : (Matrix.of p₀.1).det ≠ 0) (X Y Z W : E) :
    ContDiffAt ℝ ∞ (fun p : MatJet E (Module.finrank ℝ E) => jetRm04 p X Y Z W) p₀ := by
  unfold jetRm04
  refine ContDiffAt.sum (fun i _ => ?_)
  refine ContDiffAt.sum (fun j _ => ?_)
  refine ContDiffAt.sum (fun k _ => ?_)
  refine ContDiffAt.sum (fun l _ => ?_)
  refine contDiffAt_const.mul (ContDiffAt.sum (fun l' _ => ?_))
  exact (contDiff_jetVal l l').contDiffAt.mul (contDiffAt_jetRiemann _ hp₀ k i j l')


/-- Curvature computed from a smooth positive metric is a smooth scalar
field, including at the center of normal coordinates. -/
theorem coefficientRm04_smooth
    {b : E → E →L[ℝ] E →L[ℝ] ℝ} (smooth : ContDiff ℝ ∞ b)
    (positive : ∀ z v,v≠0 → 0<b z v v) (X Y Z W : E) :
    ContDiff ℝ ∞ (fun z => coefficientRm04 b z X Y Z W) := by
  have smoothGram : ContDiff ℝ ∞ (coefficientGram b) :=
    contDiff_iff_contDiffAt.mpr (fun _ => contDiffAt_coefficientGram smooth.contDiffAt)
  have first : ContDiff ℝ ∞ (fderiv ℝ (coefficientGram b)) :=
    (contDiff_infty_iff_fderiv.mp smoothGram).2
  have second : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (coefficientGram b))) :=
    (contDiff_infty_iff_fderiv.mp first).2
  have smoothJet : ContDiff ℝ ∞ (jet2 (coefficientGram b)) :=
    smoothGram.prodMk (first.prodMk second)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (curvature_jet_smooth_at (positive_coefficientGram_determinant_ne_zero (positive z))
    X Y Z W).comp z smoothJet.contDiffAt

end General

/-- Gaussian curvature in the Cartesian basis is continuous with no
extra regularity premise beyond the smooth positive metric. -/
theorem planar_coefficientSectional_continuous
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smooth : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v) :
    Continuous (fun z => coefficientSectional b z 1 I) :=
  (coefficientRm04_smooth smooth positive 1 I I 1).continuous.div
    (planarMetricDeterminant_continuous smooth.continuous)
    (fun z => (planarMetricDeterminant_positive symmetric positive z).ne')

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_coefficientSectional_continuous
