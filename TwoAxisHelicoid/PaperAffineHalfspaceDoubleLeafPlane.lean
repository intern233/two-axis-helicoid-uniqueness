import TwoAxisHelicoid.PaperAffineLeafHeightMinimum
import TwoAxisHelicoid.PaperAffineHalfspaceNegativeDisk
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint
import TwoAxisHelicoid.PaperNegativeHarmonicDiskForcesSingleSheet
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- A physically double leaf in any affine closed halfspace is planar when all its singular accumulation is confined to one point of the boundary plane. Both the intrinsic metric and the ordered sheets come from the actual minimal blowdown sequence. -/
theorem BlowdownRegularAtlas.double_leaf_single_accumulation_affine_halfspace_planar
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (o:E3) (absent:o∉A.leaf x) (only:closure (A.leaf x) ∩ S⊆{o})
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (nonneg:∀ q:IntrinsicBlowdownLeaf A x,0≤T (q.position-o)) :
    ∃ d:ℝ,0≤d ∧ A.leaf x⊆{y:E3|T (y-o)=d} := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  rcases A.intrinsicLeaf_affine_height_strong_minimum reg T o nonneg with pos|zero
  · obtain ⟨rad,form,comp⟩:=A.single_point_accumulation_radial_complete hfiner reg o absent only regular hits outside
    rcases A.centered_radial_complete_affine_halfspace_flat_or_negative_parameter reg T o unit pos p rad form comp with flat|data
    · obtain ⟨d,dp,h⟩:=flat
      exact ⟨d,dp.le,h⟩
    · obtain ⟨F,_,sf,geom,φ,sφ,cφ,iφ,neg⟩:=data
      obtain ⟨r,R,rp,big,inner,outer⟩:=canonical_compact_test_has_nested_radii (Ω:=(unitDiskOpen:Set ℂ)) (Or.inr rfl) cφ iφ
      exact False.elim (A.negative_harmonic_disk_forces_single_sheet_leaf hN_cont hN_unit hN_perp hfiner regular hits outside reg
        F unitDiskOpen unitDiskOpen.isOpen sf geom r rp R big outer ⟨φ,sφ,cφ,inner,neg⟩ p.position p.mem_leaf double)
  · exact ⟨0,le_rfl,fun z hz=>zero ⟨z,hz⟩⟩

end TwoAxisHelicoid.Paper
