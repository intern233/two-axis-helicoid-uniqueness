import TwoAxisHelicoid.PaperSingleLeafExactSpatialFlux
import TwoAxisHelicoid.PaperImmersedConormalChainRule
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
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
/-- The same oriented limit conormal is exact for arbitrary real differentiable
spatial parameters of the single leaf. No limit-chart presentation of the
input parameter is required. -/
theorem BlowdownRegularAtlas.single_leaf_exact_all_parameters
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y)
    (small : Tendsto a atTop (𝓝 0)) :
    let U := A.leaf x \ {0}
    ∃ (V : E3 → E3) (F : E3 → RawSpatialCoordinates), ContinuousOn V U ∧ ContinuousOn F U ∧
      (∀ y ∈ U, ‖V y‖ = 1) ∧
      (∀ y (h : y ∈ U), let n := euclideanUnitChartNormal (A.patches y (A.leaf_subset_regular xr h.1)).position 0
        V y = n ∨ V y = -n) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : E → RawSpatialCoordinates) e
        (D : E →L[ℝ] RawSpatialCoordinates), HasFDerivAt Z D e →
        (∀ᶠ w in 𝓝 e, coordinateToEuclidean (Z w) ∈ U) →
        HasFDerivAt (fun w => F (coordinateToEuclidean (Z w)))
          ((-(rawCrossContinuous (surfaceCartesianEquiv (V (coordinateToEuclidean (Z e)))))).comp D) e := by
  intro U
  obtain ⟨V,F,vc,fc,unitV,oriented,law⟩ := A.single_leaf_exact_spatial_conormal finer regular hits outside xr N nc unit orth single small
  refine ⟨V,F,vc,fc,unitV,oriented,?_⟩
  intro E _ _ Z e D dz localZ
  let y := coordinateToEuclidean (Z e)
  have ya : y ∈ U := localZ.self_of_nhds
  have yr := A.leaf_subset_regular xr ya.1
  let Q := A.patches y yr
  let P := Q.position
  have h0 : (0:ℂ) ∈ ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  obtain ⟨r,rp,_,_,within⟩ := A.leaf_contains_patch_nbhd xr ya.1 Q
  have avoid : ∀ᶠ w in 𝓝 (0:ℂ), coordinateToEuclidean (P w) ≠ 0 := by
    have close : Tendsto (fun w => coordinateToEuclidean (P w)) (𝓝 0) (𝓝 y) := Q.center ▸
      coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.analytic 0 h0).continuousAt.tendsto
    exact close (isClosed_singleton.isOpen_compl.mem_nhds ya.2)
  have inside : ∀ᶠ w in 𝓝 (0:ℂ), coordinateToEuclidean (P w) ∈ U := by
    filter_upwards [ball_mem_nhds (0:ℂ) rp,avoid] with w h n using ⟨(within w h).1,n⟩
  have dP := law y Q 0 h0 inside
  rw [Q.center] at dP
  rw [←ContinuousLinearMap.neg_comp] at dP
  have eq0 : Z e = P 0 := surfaceCartesianEquiv.symm.injective Q.center.symm
  apply immersed_conormal_chain_rule (F := F ∘ coordinateToEuclidean) (Z := P) (p := 0)
    (Q.analytic 0 h0).contDiffAt (Q.regular 0 h0) _ dP dz eq0
  intro T tn
  have covered := single_sheet_actual_patch_fills_nearby_support finer A yr (regular y yr.2) hits N nc unit orth (single y ya.1) Q tn
  have lands := (coordinateToEuclidean.continuous.continuousAt.tendsto.comp dz.continuousAt.tendsto).eventually covered
  filter_upwards [lands,localZ] with w cw wu
  obtain ⟨b,bt,eq⟩ := cw (A.leaf_subset_regular xr wu.1).1
  exact ⟨b,bt,surfaceCartesianEquiv.symm.injective eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_exact_all_parameters
