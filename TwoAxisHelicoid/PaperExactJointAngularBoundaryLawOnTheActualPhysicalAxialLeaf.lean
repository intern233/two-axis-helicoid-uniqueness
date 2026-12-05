import TwoAxisHelicoid.PaperAnalyticSlabCoordinateHasVanishingMeanCayleyDefect
import TwoAxisHelicoid.PaperUniformAngularDistributionForACenteredInnerDiskCoordinate
import TwoAxisHelicoid.PaperTrueAxialLeafHasTheExactPhysicalHeightInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate
/-- Every actual finite axial gap has the full joint limiting boundary law
for its canonical height and conjugate. The two physical faces and all their
finite conjugate locations are parametrized by the one target circle. -/
theorem raw_finite_axial_leaf_complex_height_has_the_uniform_cayley_boundary_law
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi)) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧
      let F:=centeredVerticalStripDiskMap lo hi (t:ℂ) ∘ H
      F 0=0 ∧ AnalyticOnNhd ℂ F complexUnitDisk ∧ MapsTo F complexUnitDisk complexUnitDisk ∧
        ∀f:ℂ→ℝ,ContinuousOn f (closedBall 0 1) →
        Tendsto (fun r=>Real.circleAverage (f ∘ F) 0 r) (𝓝[<] (1:ℝ)) (𝓝 (Real.circleAverage f 0 1)):=by
  obtain ⟨h,disj⟩:=raw_finite_true_axis_gap_has_disjoint_harmonic_height_boundary_data s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf gap finite
  obtain ⟨H,an,data,h0,_,_⟩:=h.exists_real_symmetric_holomorphic_height axis fp.1
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have image:=raw_actual_axial_leaf_physical_height_image_is_exact_gap s horizontal vertical finer shrinks A blowup regular hits outside
    nc unit orth axis fp conf gap
  rw [finite] at image
  let v:=fun z=>(H z).re
  have range(z:ℂ)(hz:z∈complexUnitDisk):v z∈Ioo lo hi:=by
    rw [←image]
    have pos:h.W (h.forward z)∈A.leaf (t • m):=(h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
    exact ⟨_,pos,(data z hz).1.symm⟩
  have dj(u:ℂ→ℝ)(hu:HarmonicOnNhd u complexUnitDisk)(bd:∀z∈complexUnitDisk,0≤u z ∧ u z≤v z-lo ∧ u z≤hi-v z):
      ∀z∈complexUnitDisk,u z=0:=disj u hu (fun z hz=>by simpa only [v,(data z hz).1] using bd z hz)
  obtain ⟨zero,fa,maps,lim⟩:=physical_disjoint_slab_cayley_coordinate_is_inner_in_angular_mean an range dj
  rw [h0] at zero fa maps lim
  exact ⟨h,H,an,data,h0,zero,fa,maps,centered_analytic_disk_with_vanishing_defect_has_uniform_full_boundary_law zero fa maps lim⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_axial_leaf_complex_height_has_the_uniform_cayley_boundary_law
