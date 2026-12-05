import TwoAxisHelicoid.PaperAnyEntireHorizontalPlaneOfLowOriginalSeedWindowsLiftsToOneTrueContinuousMaterialSectionOnEveryFixedClosedProjectionDiskAtArbitrarilySmallHeight
import TwoAxisHelicoid.PaperInOneTrueRegularWindowOfATranslatedPlaneOfFlatLimitGermsEveryOriginalMarkCloseEnoughToTheLevelSupportsAnExactUniformRadiusGraphWithArbitrarilySmallHeight
import TwoAxisHelicoid.PaperOnAnyCompletelyRegularHorizontalLevelOfATranslatedOriginalScalingSequenceOneActualFlatGermNecessarilyFillsTheWholePlaneWithoutAdditionalUniformChartAssumptions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Along the original centered filter, one physical planar germ on an
entire regular affine level lifts to a single true section of every compact
projected disk. All its material points have local projection coordinates. -/
theorem one_planar_germ_on_an_entirely_regular_level_of_any_centered_original_sequence_yields_true_transverse_material_sections_on_all_large_disks
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {n:E3}(un:‖n‖=1)(h:ℝ):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    let P:=concentrationPlaneProjection un
    (∀x:E3,inner ℝ n x=h→∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (Z i p) x<R→surfaceCurvatureScale (Y i) p≤B) →
    ∀{x:E3},inner ℝ n x=h → HasCenteredOriginalFlatGerm s q b l n h x →
      ∀B:ℝ,∀ε>0,∀ᶠ i in (l:Filter ℕ),∃F:C(closedBall (0:ℂ) B,s.carrier),∀z:closedBall (0:ℂ) B,
        P (Z i (F z))=z.val ∧ |inner ℝ n (Z i (F z))-h|<ε ∧ ∃V∈𝓝 (F z),InjOn (P ∘ Z i) V := by
  intro Y Z P reg x xh seed
  let _: T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have flat:=one_actual_planar_germ_fills_any_entire_regular_affine_plane_of_a_translated_original_sequence_using_only_the_true_local_curvature_bounds s q b l bp un h reg xh seed
  have at0:inner ℝ n (h • n)=h:=by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  obtain ⟨p,center⟩:=any_genuine_flat_germ_of_the_translated_original_sequence_has_a_marked_physical_sequence_converging_to_its_exact_spatial_point (flat _ at0)
  have emb(i:ℕ):IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp
    (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding
  apply one_complete_plane_of_low_material_seed_windows_gives_an_actual_projection_section_on_every_closed_disk (l:Filter ℕ) Z emb un h p center
  intro v height
  obtain ⟨R,rp,B,cap⟩:=reg v height
  exact ⟨R/2,half_pos rp,every_low_original_seed_under_a_whole_plane_of_flat_translated_germs_has_one_uniform_projected_disk_with_any_fixed_height_tolerance s q b l finer bp un h v rp B flat cap⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_planar_germ_on_an_entirely_regular_level_of_any_centered_original_sequence_yields_true_transverse_material_sections_on_all_large_disks
