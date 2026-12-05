import TwoAxisHelicoid.PaperAllTrueRawBlowdownsOfANonfillableTwoAxisSurfaceAreFullParallelPlaneFoliations
import TwoAxisHelicoid.PaperOneDirectionControlsAllOriginalCompanionGrowthAndOffAxisCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Actual off-axis curvature and unoriented normal flattening, together
with global sublinearity of every original true axial conjugate at infinity.
No growth condition is supplied on the companion. -/
theorem nonfillable_original_surface_has_unconditional_off_axis_flattening_and_sublinear_true_conjugates
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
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
  have all:=every_raw_blowdown_in_the_nonfillable_true_frame_foliates_all_space_by_full_punctured_planes
    s hs normal hT no horizontal vertical axis common
  constructor
  · intro κ kp ε ep
    have full:HasFullPuncturedFlatLevelsAtEveryOriginalScale s m:=by
      intro a pos sh
      obtain ⟨k,S,L,l,mono,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
      have allc:=(all (a ∘ k) (sh.comp mono.tendsto_atTop) finer A org blow reg hits outside).2.2
      refine ⟨k,S,L,l,A,mono,finer,reg,hits,outside,?_⟩
      intro x off
      exact ⟨((allc (inner ℝ x m)).2 x rfl off).1,(allc (inner ℝ x m)).1⟩
    obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
    exact full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone s unit orth m full kp ep
  · intro K Y R ck rc ru ro law ε ep
    obtain ⟨B,D,_,est⟩:=no_fill_true_axial_companion_always_has_linear_growth_outside_a_fixed_ball
      s hs normal hT no horizontal vertical axis common ck Y R law
    obtain ⟨K',Z,d,dp,_,cz,_,agree,_,law',cap⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials
      s ck Y R law
    obtain ⟨_,_,growth⟩:=cap m B D est
    have sub:=original_linear_axial_conjugate_growth_improves_to_uniform_sublinear_growth s hs normal hT no horizontal vertical axis
      (by
        intro a sh l finer S L A org blow reg hits outside
        have flat:=common a sh finer A org blow reg hits outside
        have clean:=two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hT no horizontal vertical
          finer sh A blow reg hits outside flat
        exact ⟨flat,raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer sh A
          blow reg hits outside A.closedL m axis flat clean⟩) K' Z R cz rc ru ro law' growth
    obtain ⟨r,rp,anim⟩:=sub ε ep
    refine ⟨max d r,dp.trans_le (le_max_left _ _),?_⟩
    intro p large
    have z:=anim p ((le_max_right _ _).trans large)
    rwa [agree p ((le_max_left _ _).trans large)] at z

/-- The two genuine axes and failure of filling themselves select one
physical direction admitting the full off-axis and original conjugate
conclusions at once. -/
theorem one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    :let X:=coordinateToEuclidean ∘ s.position
     ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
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
  obtain ⟨m,axis,lim,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hT no horizontal vertical
  refine ⟨m,axis,lim,nonfillable_original_surface_has_unconditional_off_axis_flattening_and_sublinear_true_conjugates
    s hs normal hT no horizontal vertical axis ?_⟩
  intro a sh l finer S L A org blow reg hits outside
  exact (all a sh finer A org blow reg hits outside).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillable_original_surface_has_unconditional_off_axis_flattening_and_sublinear_true_conjugates
#print axioms TwoAxisHelicoid.Paper.one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates

