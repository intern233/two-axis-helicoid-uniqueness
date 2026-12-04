import TwoAxisHelicoid.PaperPhysicalSingleLeafAllParameterConormal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S)


variable (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)

include finer regular hits outside nc unit orth xr in
/-- The vector-valued flux of every physically closed smooth curve on
an actual single leaf away from the origin vanishes. -/
theorem BlowdownRegularAtlas.single_leaf_all_closed_curve_flux_zero
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y)
    (small : Tendsto a atTop (𝓝 0)) :
    let U := A.leaf x \ {0}
    ∃ V : E3 → E3, ContinuousOn V U ∧ (∀ y ∈ U, ‖V y‖ = 1) ∧
      (∀ y (h : y ∈ U), let n := euclideanUnitChartNormal (A.patches y (A.leaf_subset_regular xr h.1)).position 0
        V y = n ∨ V y = -n) ∧
      ∀ (γ : ℝ → RawSpatialCoordinates) (t₀ t₁ : ℝ), t₀ ≤ t₁ → ContDiff ℝ 1 γ →
        (∀ t ∈ Icc t₀ t₁,coordinateToEuclidean (γ t) ∈ U) → γ t₀ = γ t₁ →
        (∫ t in t₀..t₁, surfaceCartesianEquiv (V (coordinateToEuclidean (γ t))) ⨯₃ deriv γ t) = 0 := by
  intro U
  obtain ⟨V,F,vc,fc,unitV,sign,law⟩ := A.single_leaf_exact_all_parameters finer regular hits outside xr N nc unit orth single small
  refine ⟨V,vc,unitV,sign,?_⟩
  intro γ t₀ t₁ ord smooth lands closed
  let X := coordinateToEuclidean ∘ γ
  let A' := fun t => surfaceCartesianEquiv (V (X t))
  let B := fun t => rawCrossContinuous (A' t) (deriv γ t)
  have ct : Continuous X := coordinateToEuclidean.continuous.comp smooth.continuous
  have va : ContinuousOn A' (Icc t₀ t₁) :=
    surfaceCartesianEquiv.continuous.comp_continuousOn (vc.comp ct.continuousOn lands)
  have cb : ContinuousOn B (Icc t₀ t₁) := (rawCrossContinuous.continuous.comp_continuousOn va).clm_apply
    (smooth.continuous_deriv (by norm_num)).continuousOn
  have int : IntervalIntegrable B MeasureTheory.volume t₀ t₁ :=
    (uIcc_of_le ord ▸ cb : ContinuousOn B (uIcc t₀ t₁)).intervalIntegrable
  have df (t : ℝ) (ht : t ∈ Ioo t₀ t₁) : HasDerivAt (fun w => -F (X w)) (B t) t := by
    have dom : ∀ᶠ w in 𝓝 t, X w ∈ U :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun w hw => lands w ⟨hw.1.le,hw.2.le⟩
    have dg := (smooth.differentiable (by norm_num) t).hasFDerivAt
    have derivative := (law ℝ γ t _ dg dom).hasDerivAt.neg
    simpa only [B,A',X,Function.comp_apply,ContinuousLinearMap.comp_apply,_root_.neg_apply,
      neg_neg,deriv,Pi.neg_apply] using! derivative
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ord (fc.comp ct.continuousOn lands).neg df int
  change (∫ t in t₀..t₁, B t) = 0
  rw [integral]
  change -F (coordinateToEuclidean (γ t₁)) - -F (coordinateToEuclidean (γ t₀)) = 0
  rw [closed,sub_self]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_all_closed_curve_flux_zero
