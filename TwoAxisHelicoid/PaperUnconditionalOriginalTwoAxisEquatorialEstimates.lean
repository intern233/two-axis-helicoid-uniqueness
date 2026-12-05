import TwoAxisHelicoid.PaperOriginalEquatorialConeNormalAndCurvature
import TwoAxisHelicoid.PaperEitherActualAxisSeparatesIdealWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- In any raw blowdown of a nonfillable two-axis surface each flat central
plane is regular everywhere away from the origin. Both material barriers
are constructed from the original two complete straight lines. -/
theorem two_axis_no_fill_every_flat_central_plane_regular_away_from_zero
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S_0 L:Set E3} (A:BlowdownRegularAtlas s a l S_0 L)
    (blowup : ∀ x ∈ S_0, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S_0,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0):∀z∈S_0,inner ℝ z m=0→z=0:=by
  let _:=S
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  have ax:x1Axis⊆M:=by
    rintro p ⟨t,rfl⟩
    obtain ⟨q,hq⟩:=horizontal t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean hq⟩
  have az:x3Axis⊆M:=by
    rintro p ⟨t,rfl⟩
    obtain ⟨q,hq⟩:=vertical t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean hq⟩
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨sx,sz⟩:=both_actual_axes_individually_separate_round_ideal_windows ⟨s,hs⟩ normal hS ax az d rp rr atlas core target atR cofinal
  have origin:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  exact separated_true_axis_windows_force_regular_punctured_central_plane s hs normal hS j jp d rp rr atlas target cofinal core atR
    finer shrinks A origin blowup regular hits outside sx sz flat

/-- A fixed central coordinate plane controls the actual curvature and
unoriented Gauss normals of the original nonfillable two-axis surface in
a whole cone at infinity for every requested normal tolerance. -/
theorem two_axis_no_fill_has_original_equatorial_cone_estimates
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    :let X:=coordinateToEuclidean ∘ s.position
     ∃k:Fin 3,let m:E3:=EuclideanSpace.single k 1
       ∀ε:ℝ,0<ε→∃δ>0,∃R>0,∀q:s.carrier,R≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
         ‖X q‖*surfaceCurvatureScale s.position q≤32 ∧ (‖N (X q)-m‖<ε ∨ ‖N (X q)+m‖<ε):=by
  intro X
  obtain ⟨k,_,every⟩:=two_axes_no_fill_one_coordinate_plane_for_every_raw_blowdown s hs normal hS no horizontal vertical
  refine ⟨k,?_⟩
  intro m ε ep
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  apply regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s un orth _ ep
  intro a pos sh
  obtain ⟨φ,P,L,l,mono,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
  have shrink:=sh.comp mono.tendsto_atTop
  have flat:=(every (a ∘ φ) shrink finer A blow reg hits outside).1
  exact ⟨φ,P,L,l,A,mono,finer,reg,hits,outside,flat,
    two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hS no horizontal vertical
      finer shrink A blow reg hits outside flat⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_no_fill_every_flat_central_plane_regular_away_from_zero
#print axioms TwoAxisHelicoid.Paper.two_axis_no_fill_has_original_equatorial_cone_estimates
