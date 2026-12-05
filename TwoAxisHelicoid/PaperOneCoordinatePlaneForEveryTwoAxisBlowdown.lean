import TwoAxisHelicoid.PaperFixedCoordinateNormalAcrossAllPhysicalScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- Failure of the original one-point conformal extension forces a fixed
coordinate central plane in EVERY raw blowdown on EVERY shrinking sequence.
The same fixed normal governs all its other genuinely flat levels as well. -/
theorem two_axes_no_fill_one_coordinate_plane_for_every_raw_blowdown
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃k:Fin 3,let m:E3:=EuclideanSpace.single k 1
      originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
      ∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0 ∧ ∀(n:E3)(c:ℝ),IsFlatBlowdownPlane A n c→n=m ∨ n= -m:=by
  let _:=S
  intro X
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨k,limit⟩:=fixed_collar_two_axis_surface_has_one_scale_independent_normal s hs normal hS j jp d rp rr atlas target cofinal core atR horizontal vertical
  refine ⟨k,limit,?_⟩
  intro a sh l finer P L A blowup reg hits outside
  let m:E3:=EuclideanSpace.single k 1
  have unit:‖m‖=1:=by simp [m]
  have dim:dimH P≤1:=(raw_blowdown_singular_projection_cover s a sh finer A blowup reg hits outside).1
  obtain ⟨x,height,free⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim unit 0
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have fp:IsFlatBlowdownPlane A m 0:=A.flat_plane_of_original_normal_approximations finer reg hits outside (N ∘ X)
    un orth unit ⟨x,free,(real_inner_comm _ _).trans height⟩ (limit.on_filter A.positive (sh.mono_left finer))
  exact ⟨fp,fun n c flat=>flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blowup reg hits outside flat fp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axes_no_fill_one_coordinate_plane_for_every_raw_blowdown
