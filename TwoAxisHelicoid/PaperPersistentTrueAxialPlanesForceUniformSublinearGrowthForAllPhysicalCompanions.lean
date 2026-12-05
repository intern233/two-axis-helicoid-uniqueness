import TwoAxisHelicoid.PaperTheActualConjugateHeightVanishesOnEveryBoundedMaterialBlowdownAndIsUniformlySublinearAtInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper.TrueCentralAxis
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace


/-- Actual off-axis curvature and unoriented normal flattening, together
with global sublinearity of every original true axial conjugate at infinity.
No growth condition is supplied on the companion. -/
theorem persistent_axial_planes_force_uniform_sublinearity_of_every_true_axial_companion
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    :let X:=coordinateToEuclidean ∘ s.position
    (∀κ>0,∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖ → κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖ →
      ‖X p‖*surfaceCurvatureScale s.position p<ε ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) ∧
    ∀(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K →
      Continuous (coordinateToEuclidean ∘ R) → (∀q,‖coordinateToEuclidean (R q)‖=1) →
      (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) →
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) →
      ∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖ → |inner ℝ m (coordinateToEuclidean (Y p))|<ε*‖X p‖:=by
  intro X
  subst M
  have all:=a_persistent_central_plane_perpendicular_to_an_actual_contained_axis_forces_the_full_parallel_foliation_on_every_blowdown
    s rfl normal hT horizontal vertical axis common
  constructor
  · intro κ kp ε ep
    have full:HasFullPuncturedFlatLevelsAtEveryOriginalScale s m:=by
      intro a pos sh
      obtain ⟨k,S,L,l,mono,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
      have allc:=(all (a ∘ k) (sh.comp mono.tendsto_atTop) finer A org blow reg hits outside).2.2
      refine ⟨k,S,L,l,A,mono,finer,reg,hits,outside,?_⟩
      intro x off
      exact ⟨((allc (inner ℝ x m)).2 x rfl off).1,(allc (inner ℝ x m)).1⟩
    obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
    exact full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone s unit orth m full kp ep
  · intro K Y R ck rc ru ro law ε ep
    obtain ⟨B,D,_,est⟩:=the_actual_axial_conjugate_has_at_most_linear_spatial_growth_at_infinity_under_a_persistent_central_plane
      s normal hT horizontal vertical axis common ck Y R law
    obtain ⟨K',Z,d,dp,_,cz,_,agree,_,law',cap⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials
      s ck Y R law
    obtain ⟨_,_,growth⟩:=cap m B D est
    have sub:=original_linear_axial_conjugate_growth_improves_to_uniform_sublinear_growth s rfl normal hT horizontal vertical axis
      (by
        intro a sh l finer S L A org blow reg hits outside
        have flat:=common a sh finer A org blow reg hits outside
        have clean:=the_genuine_two_sided_end_cut_along_a_contained_axis_excludes_every_nonzero_singularity_on_its_central_flat_plane s normal hT horizontal vertical
          finer sh A blow reg hits outside axis flat
        exact ⟨flat,raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer sh A
          blow reg hits outside A.closedL m axis flat clean⟩) K' Z R cz rc ru ro law' growth
    obtain ⟨r,rp,anim⟩:=sub ε ep
    refine ⟨max d r,dp.trans_le (le_max_left _ _),?_⟩
    intro p large
    have z:=anim p ((le_max_right _ _).trans large)
    rwa [agree p ((le_max_left _ _).trans large)] at z


end TwoAxisHelicoid.Paper.TrueCentralAxis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.persistent_axial_planes_force_uniform_sublinearity_of_every_true_axial_companion
