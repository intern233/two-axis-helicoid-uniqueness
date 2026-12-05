import TwoAxisHelicoid.PaperEveryTrueAxialSingularityHasTheSameLipschitzHorizontalVectorConjugateTrace
import TwoAxisHelicoid.PaperEveryOriginalPlanarSheetCarriesTheOrientedQuarterTurnOfItsActualAxisVectorTrace
import TwoAxisHelicoid.PaperFullPhysicalVectorProfilesAreDetectedByTheirEuclideanScalarProjections
import TwoAxisHelicoid.PaperEveryPhysicalProjectionOfTheCompleteOriginalConjugateVectorHasLinearGrowth
import TwoAxisHelicoid.PaperAllTrueRawBlowdownsOfANonfillableTwoAxisSurfaceAreFullParallelPlaneFoliations
import TwoAxisHelicoid.PaperOriginalLinearCompanionGrowthForcesZeroScaledValuesAtTheCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- Every shrinking geometric scale has one horizontal 1-Lipschitz axial
trace. Every original sample with a nonzero spatial limit approaches its
exact planar vector profile after applying its own local orientation sign. -/
theorem every_original_material_sheet_of_the_nonfillable_surface_has_the_exact_signed_vector_conjugate_profile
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
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)

    (rc:Continuous (coordinateToEuclidean ∘ R))(unitR:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0):
    (∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (_A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
    ∃G:ℝ→E3,G 0=0 ∧ LipschitzWith 1 G ∧ (∀t,inner ℝ m (G t)=0) ∧
      ∀x:E3,x≠0 → ∀q:ℕ→s.carrier,
        Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x) →
        Tendsto (fun i=>a i • coordinateToEuclidean (Y (q i))+
          originalPoleOrientationSign m (coordinateToEuclidean (R (q i))) •
            originalPhysicalPlaneQuarterTurn m (a i • coordinateToEuclidean (s.position (q i)))) (l:Filter ℕ) (𝓝 (G (inner ℝ x m)))):=by
  obtain ⟨T',Z,D,_,_,cz,_,eq,cap,lawZ,_⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials s ck Y R law
  have grows(v:E3):∃B:ℝ,∀p,|inner ℝ v (coordinateToEuclidean (Z p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖):=by
    apply no_fill_every_physical_projection_of_the_whole_true_conjugate_has_global_linear_growth_after_core_cutoff s hs normal hT no horizontal vertical axis common ck Y R law v _ (D:=D)
    · intro C
      obtain ⟨B,b⟩:=cap C
      exact ⟨‖v‖*B,fun p h=>(abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (b p h) (norm_nonneg _))⟩
    · intro p hp
      rw [eq p hp]
  intro a sh l finer S L A org blow reg hits outside
  have small:=sh.mono_left finer
  have full:=every_raw_blowdown_in_the_nonfillable_true_frame_foliates_all_space_by_full_punctured_planes s hs normal hT no horizontal vertical axis common a sh finer A org blow reg hits outside
  have ht(t:ℝ):inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,(full.2.2 0).1.1,one_pow,mul_one]
  have conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m):=by
    intro z hz
    rw [full.1] at hz
    obtain ⟨t,rfl⟩:=hz
    rw [ht]
    exact ⟨rfl,(full.2.2 t).1⟩
  obtain ⟨G,g0,lip,perp,trace⟩:=every_original_sample_at_every_nonzero_true_axial_singularity_has_one_common_horizontal_lipschitz_vector_trace
    s cz Z R lawZ (hs.symm ▸ normal) horizontal vertical finer sh A blow reg hits outside axis (full.2.2 0).1 conf
    (fun t=>full.1 ▸ ⟨t,rfl⟩)
  refine ⟨G,g0,lip,perp,?_⟩
  intro x nz q cv
  have same:=original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit (coordinateToEuclidean ∘ s.position) eq A.positive small nz cv
  apply Tendsto.congr' (f₁:=fun i=>a i • coordinateToEuclidean (Z (q i))+originalPoleOrientationSign m (coordinateToEuclidean (R (q i))) • originalPhysicalPlaneQuarterTurn m (a i • coordinateToEuclidean (s.position (q i)))) (by
    filter_upwards [same] with i hi; rw [hi])
  apply all_signed_planar_remainder_limits_give_the_complete_original_vector_conjugate_profile
  intro v
  let c:=inner ℝ x m
  have ax(q':ℕ→s.carrier)
      (cc:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q' i))) (l:Filter ℕ) (𝓝 (c • m))):
      Tendsto (fun i=>inner ℝ v (a i • coordinateToEuclidean (Z (q' i)))) (l:Filter ℕ) (𝓝 (inner ℝ v (G c))):=by
    by_cases zero:c=0
    · rw [zero,zero_smul] at cc
      rw [zero,g0,inner_zero_right]
      obtain ⟨B,b⟩:=grows v
      exact linear_original_companion_growth_forces_vanishing_on_every_scaled_sample_at_the_origin A.positive small
        (coordinateToEuclidean ∘ s.position) (coordinateToEuclidean ∘ Z) v b q' cc
    · exact (tendsto_const_nhds (x:=v)).inner (trace c zero q' cc)
  by_cases onAxis:x=c • m
  · have center:=onAxis ▸ cv
    exact true_signed_material_plane_remainder_converges_to_the_original_axial_fiber_value a s.position Z R m v q center (ax q center)
  · obtain ⟨xr,leaf,cl⟩:=(full.2.2 c).2 x rfl onAxis
    exact observed_planar_conjugate_remainders_on_all_original_sheets_have_the_exact_axis_limit s finer small A org reg hits outside
      cz Z R rc unitR orthR lawZ (full.2.2 c).1 xr (fun y hy=>((leaf ▸ hy):y∈{y:E3|inner ℝ y m=c}\{c • m}).1)
      (cl ▸ ht c) v ax q cv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sheet_of_the_nonfillable_surface_has_the_exact_signed_vector_conjugate_profile
