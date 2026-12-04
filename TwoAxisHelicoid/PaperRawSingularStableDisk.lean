import TwoAxisHelicoid.PaperRawRemovableDoubleLeaf
import TwoAxisHelicoid.PaperHarmonicLeafDiskLift
import TwoAxisHelicoid.TwoAxisPuncturedDiskCoverStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Metric Manifold InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix
variable
    (s : PaperSurface) (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {o : E3} (so : o ∈ S) (nz : o ≠ 0)
    {x:E3} (xr:x∈L \ S)
include shrinks finer blowup regular hits outside so nz xr

private theorem raw_punctured_harmonic_disk_double_at_center_leaf
    {N:s.carrier→E3} (hc:Continuous N) (hn:∀ q,‖N q‖=1)
    (hp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
    (Y:ℂ→Fin 3→ℝ) (center:coordinateToEuclidean (Y 0)=o)
    (hy:∀ᶠ z in 𝓝 (0:ℂ),(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z)
    (iy:Injective (fderiv ℝ Y 0)) (inside:∀ᶠ z in 𝓝 (0:ℂ),z≠0 → coordinateToEuclidean (Y z)∈A.leaf x) :
    HasDoubleNormalSheets s N a l S L x := by
  obtain ⟨_,⟨⟨y,yr,rfl⟩,disk⟩,_⟩ := raw_blowdown_nonzero_singular_has_unique_smoothly_extending_leaf
    s a shrinks finer A blowup regular hits outside so nz
  have double := raw_removable_leaf_double_throughout s hc hn hp a shrinks finer A blowup regular hits outside so nz yr disk
  obtain ⟨F,p,fp,hF,iF,lF⟩ := disk.harmonic_chart
  have equal := minimal_punctured_disk_germs_through_singular_have_same_leaf A so xr yr Y F center fp
    hy hF iy iF inside lF
  exact double x (equal ▸ A.mem_leaf_self x)

/-- The full coefficient-one Jacobi inequality on a filled disk through a
nonzero singular point follows from its actual harmonic conformal immersion
and membership of its punctured image in a regular leaf. -/
theorem raw_removable_singular_disk_is_stable
    (Y:ℂ→Fin 3→ℝ) {r:ℝ} (rp:0<r) (center:coordinateToEuclidean (Y 0)=o)
    (hy:∀ z∈ball (0:ℂ) r,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    (into:∀ z∈ball (0:ℂ) r \ {0},coordinateToEuclidean (Y z)∈A.leaf x)
    (φ:ℂ→ℝ) (sm:ContDiff ℝ ∞ φ) (compact:HasCompactSupport φ) (support:tsupport φ⊆ball 0 r) :
    0 ≤ ∫ z:ℂ, planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2 := by
  obtain ⟨N,hc,hn,hp⟩ := paper_surface_exists_continuous_unit_normal s
  have near : ∀ᶠ z in 𝓝 (0:ℂ), z∈ball 0 r := ball_mem_nhds _ rp
  have db := raw_punctured_harmonic_disk_double_at_center_leaf s a shrinks finer A blowup regular hits outside
    so nz xr hc hn hp Y center (near.mono fun z hz=>⟨(hy z hz).1,(hy z hz).2.1⟩)
    (hy 0 (mem_ball_self rp)).2.2 (near.mono fun z hz ne=>into z ⟨hz,ne⟩)
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let _ := A.intrinsicLeaf_isManifold xr
  obtain ⟨F,hF⟩ := A.harmonic_disk_smooth_intrinsic_lift finer regular xr Y
    (isOpen_ball.sdiff isClosed_singleton) (fun z hz=>hy z hz.1) into
  exact A.double_leaf_punctured_disk_filled_stable hc hn hp finer regular hits outside xr
    ⟨x,A.mem_leaf_self x⟩ db rp Y F hy hF φ sm compact support

/-- An entire regular harmonic conformal plane whose punctured image lies
in a regular leaf and whose center is a nonzero singularity must be planar.
No covering map or double-sheet assumption enters this statement. -/
theorem raw_entire_disk_through_nonzero_singularity_is_planar
    (Y:ℂ→Fin 3→ℝ) (center:coordinateToEuclidean (Y 0)=o)
    (hy:∀ z,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    (into:∀ z≠0,coordinateToEuclidean (Y z)∈A.leaf x) :
    let n:=harmonicChartNormal Y 0
    n ⬝ᵥ n=1 ∧ (∀ z,harmonicChartNormal Y z=n) ∧ ∀ z,n ⬝ᵥ (Y z-Y 0)=0 := by
  obtain ⟨N,hc,hn,hp⟩ := paper_surface_exists_continuous_unit_normal s
  have db := raw_punctured_harmonic_disk_double_at_center_leaf s a shrinks finer A blowup regular hits outside
    so nz xr hc hn hp Y center (Eventually.of_forall (fun z=>⟨(hy z).1,(hy z).2.1⟩))
    (hy 0).2.2 (Eventually.of_forall into)
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let _ := A.intrinsicLeaf_isManifold xr
  obtain ⟨F,hF⟩ := A.harmonic_disk_smooth_intrinsic_lift finer regular xr Y
    (isClosed_singleton (x:=(0:ℂ))).isOpen_compl (fun z _=>hy z) into
  exact A.double_leaf_punctured_plane_immersion_planar hc hn hp finer regular hits outside xr
    ⟨x,A.mem_leaf_self x⟩ db Y F hy hF
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_removable_singular_disk_is_stable
#print axioms TwoAxisHelicoid.Paper.raw_entire_disk_through_nonzero_singularity_is_planar
