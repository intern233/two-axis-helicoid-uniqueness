import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneExactFixedPlaneOnWhichItsEntireProperlyEmbeddedOrderedMultiturnSpiralsExtendToInfinityWithAllNormalsAndRadiusWeightedCurvaturesUniformlyFlattening
import TwoAxisHelicoid.PaperEachOfArbitrarilyManyDisjointTrueHalfTurnWedgesOnOneProperInfiniteSpiralHasADistinctActualImaginaryHeightFiberWheneverItsPhysicalHeightHasOppositeSignsOnTheTwoRays
import TwoAxisHelicoid.PaperAnyMeromorphicPhysicalHeightPoleInAGenuinePunctureChartUniformlyBoundsTheNumberOfDistinctEscapingMaterialMarksAtZeroHeightAndAnyOnePrescribedAbsoluteConjugateValue
import TwoAxisHelicoid.PaperEveryDirectionTransverseToAFixedPhysicalPlaneHasOppositeStrictTrueHeightSignsOnTwoAntipodalRaysOfEveryShallowOriginalSheetUniformlyOnAllTheirIntegerTurns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace

/-- Every possible pole of a complexified physical height, in every
actual puncture chart, points along the same geometrically sampled normal
of the unmarked original surface. -/
theorem on_every_original_unmarked_surface_the_real_physical_height_of_any_genuine_pole_must_point_in_its_fixed_actual_spiral_axis
    (s:PaperSurface):
    ∃(N:E3→E3)(m:E3),IsGeometricUnitNormalField s.image N ∧ ∃_un:‖m‖=1,
      originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m ∧
      ∀(E:PuncturedComplexEnd s.image)(v:E3)(H:ℂ→ℂ),MeromorphicAt H 0 → meromorphicOrderAt H 0<0 →
       (∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=inner ℝ (E.coord.symm z:E3) v) → v=inner ℝ v m • m:=by
  obtain ⟨N,m,normal,un,plane,spirals⟩:=every_unmarked_original_embedded_minimal_punctured_torus_has_one_exact_fixed_physical_plane_and_genuine_proper_closed_embedded_multiturn_spirals_extending_to_infinity_in_that_plane s
  refine ⟨N,m,normal,un,plane,?_⟩
  intro E v H mer neg given
  obtain ⟨d,hd⟩:=WithTop.ne_top_iff_exists.mp neg.ne_top
  have dn:d<0:=WithTop.coe_lt_coe.mp (by rw [hd,WithTop.coe_zero];exact neg)
  let n:=(-d).toNat
  have lift:(n:ℤ)= -d:=Int.toNat_of_nonneg (by omega)
  have np:0<n:=by omega
  have order:meromorphicOrderAt H 0=((-(n:ℤ):ℤ):WithTop ℤ):=by rw [lift,neg_neg];exact hd.symm
  obtain ⟨esc,U,big,cont,valence⟩:=a_meromorphic_height_pole_in_an_actual_puncture_has_uniformly_bounded_combined_material_valence_at_zero_real_part_and_any_absolute_conjugate_value E mer np order
  let P:=concentrationPlaneProjection un
  suffices proj:P v=0 by
    have law:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map un (Or.inl (rfl:(1:ℝ)=1))).1 v
    simpa only [show concentrationPlaneProjection un v=0 from proj,map_zero,zero_add] using law.symm
  by_contra tr
  obtain ⟨t,tp,α,positive,rays⟩:=a_nonaxial_physical_direction_has_strict_opposite_material_height_signs_on_two_antipodal_rays_on_every_turn_of_every_sufficiently_shallow_spiral un v tr
  let j:=2*n+1
  let B:=max 1 (t+(j:ℝ))
  obtain ⟨η,ep,select⟩:=spirals B (le_max_left _ _)
  let ε:=min η (α/8)
  have small:ε∈Ioc (0:ℝ) η:=⟨lt_min ep (by positivity),min_le_left _ _⟩
  obtain ⟨δ,dp,allF⟩:=select ε small 1 one_pos 1 le_rfl
  let a:=δ/2
  have ap:0<a:=by dsimp [a];linarith
  obtain ⟨F,emb,proper,geom,_⟩:=allF a ⟨ap,by dsimp [a];linarith⟩
  let X:=coordinateToEuclidean ∘ s.position
  let cc:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let e:s.carrier≃ₜs.image:=cc.isEmbedding.toHomeomorph
  let F':C(Ici (1:ℝ) × Icc (0:ℝ) B,s.image):=⟨e ∘ F,e.continuous.comp F.continuous⟩
  let L:=fun p:s.image=>inner ℝ (p:E3) v
  have src:∀ᶠ p in cocompact s.image,p∈E.coord.source:=by change E.coord.source∈cocompact s.image;simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have chart:Tendsto E.coord (cocompact s.image) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ hp=>E.coord_ne_zero hp⟩
  have realpart:∀ᶠ p in cocompact s.image,((H ∘ E.coord) p).re=L p:=by
    filter_upwards [src,chart given] with p hp val
    change (H (E.coord p)).re=inner ℝ (E.coord.symm (E.coord p):E3) v at val
    simpa only [Function.comp_apply,E.coord.left_inv hp,L] using val
  have thin:8*ε≤α:=by have h:=min_le_right η (α/8);dsimp [ε];linarith
  have signs(i:Fin j)(r:Ici (1:ℝ))(b c:Icc (0:ℝ) B)(eqb:b.val=t+i.val)(eqc:c.val=t+i.val+1/2):
      L (F' (r,b))≤0 ∧ 0≤L (F' (r,c)):=by
    have rp:0<r.val:=lt_of_lt_of_le one_pos r.property
    have applyRay(y:Icc (0:ℝ) B):=rays i.val r.val rp (a • X (F (r,y)))
      ((geom r y).2.1.trans (mul_le_mul_of_nonneg_right thin rp.le))
    have left:inner ℝ (a • X (F (r,b))) v<0:=(applyRay b).1 (by simpa only [←eqb] using (geom r b).1)
    have right:0 < inner ℝ (a • X (F (r,c))) v:=(applyRay c).2 (by simpa only [←eqc] using (geom r c).1)
    rw [real_inner_smul_left] at left right
    change inner ℝ (X (F (r,b))) v≤0 ∧ 0 ≤ inner ℝ (X (F (r,c))) v
    constructor
    · by_contra! bad
      exact (not_lt_of_ge (mul_nonneg ap.le bad.le)) left
    · by_contra! bad
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ap.le bad.le)) right
  obtain ⟨b,pins,inject,whereU,values⟩:=each_disjoint_half_turn_of_one_proper_infinite_spiral_contributes_a_distinct_actual_mark_at_one_common_zero_real_height_and_absolute_imaginary_height tp (le_max_right 1 (t+(j:ℝ))) F'
    (e.injective.comp emb.injective) (e.isProperMap.comp proper) esc big cont L realpart signs
  have bound:=valence b pins inject whereU values
  dsimp [j] at bound
  omega
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_original_unmarked_surface_the_real_physical_height_of_any_genuine_pole_must_point_in_its_fixed_actual_spiral_axis
