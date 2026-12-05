import TwoAxisHelicoid.PaperTheFixedSampledUnorientedPlaneOfAGenuineUnmarkedOriginalSurfaceIsIndependentOfTheChoiceOfActualGaussFieldAndEveryPossibleComplexHeightPoleIsAlongThatPlaneNormal
import TwoAxisHelicoid.PaperEveryMeromorphicPrimitiveOfTheTrueFixedSpiralHeightOfAnArbitraryConformallyFilledOriginalUnmarkedSurfaceHasExactlyOnePoleSheetAndItsActualHeightDifferentialHasADoublePole
import TwoAxisHelicoid.PaperEveryGenuineMeromorphicDirectionalHeightDifferentialOnAnArbitraryConformallyFilledUnmarkedOriginalSurfaceIsAlongItsActualFixedPhysicalSpiralAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- For an arbitrary original unmarked surface, the only remaining
analytic input for the *height* pole is meromorphicity itself: the order
is necessarily exactly two in every genuine oriented compactifying chart. -/
theorem any_nonzero_physical_directional_height_differential_extending_meromorphically_in_any_genuine_puncture_chart_of_an_unmarked_original_surface_has_a_pole_of_order_exactly_two
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}
    (normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀v:E3,v≠0 → MeromorphicAt (paperChartDirectionalHeight N E.coord v) 0 →
      meromorphicOrderAt (paperChartDirectionalHeight N E.coord v) 0=((-2:ℤ):WithTop ℤ):=by
  obtain ⟨s,rfl⟩:=raw
  let _:=S
  intro E he v vn mv
  obtain ⟨H,mer,neg,data⟩:=every_meromorphic_nonzero_directional_differential_of_an_unmarked_original_surface_gives_an_actual_height_primitive_with_a_pole ⟨s,rfl⟩ normal hS E he v vn mv
  obtain ⟨u,pick⟩:=the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy s normal
  obtain ⟨m,mu,_,fixed⟩:=every_geometrically_sampled_central_plane_choice_on_an_unmarked_original_surface_has_a_fixed_unoriented_limit_and_physically_samples_this_plane_at_all_scales s normal pick
  let α:=inner ℝ v m
  have parallel:v=α • m:=for_every_all_scale_sampled_normal_in_any_chosen_actual_gauss_field_every_meromorphic_height_primitive_on_an_unmarked_original_surface_has_parallel_physical_direction s normal mu fixed E v H mer neg (data.mono fun _ h=>h.1)
  have nonzero:α≠0:=by intro ze;apply vn;simpa only [ze,zero_smul] using parallel
  let c:ℂ:=((α⁻¹:ℝ):ℂ)
  have cn:c≠0:=by dsimp only [c];exact_mod_cast inv_ne_zero nonzero
  let G:=fun z:ℂ=>c*H z
  have con:MeromorphicAt (fun _:ℂ=>c) 0:=analyticAt_const.meromorphicAt
  have gm:MeromorphicAt G 0:=con.mul mer
  have eq:meromorphicOrderAt G 0=meromorphicOrderAt H 0:=by
    change meromorphicOrderAt ((fun _:ℂ=>c)*H) 0=_
    rw [meromorphicOrderAt_mul con mer,meromorphicOrderAt_const,ite_eq_right cn,zero_add]
  have real:∀ᶠ z in 𝓝[≠] (0:ℂ),(G z).re=inner ℝ (E.coord.symm z:E3) m:=by
    filter_upwards [data] with z val
    change (((α⁻¹:ℝ):ℂ)*H z).re=_
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,val.1]
    have measure:inner ℝ (E.coord.symm z:E3) v=α*inner ℝ (E.coord.symm z:E3) m:=(congrArg (fun w:E3=>inner ℝ (E.coord.symm z:E3) w) parallel).trans (real_inner_smul_right _ _ _)
    rw [measure,←mul_assoc,inv_mul_cancel₀ nonzero,one_mul]
  obtain ⟨d,hd⟩:=WithTop.ne_top_iff_exists.mp neg.ne_top
  have dn:d<0:=WithTop.coe_lt_coe.mp (by rw [hd,WithTop.coe_zero];exact neg)
  let n:=(-d).toNat
  have lift:(n:ℤ)= -d:=Int.toNat_of_nonneg (by omega)
  have np:0<n:=by omega
  have ord:meromorphicOrderAt G 0=((-(n:ℤ):ℤ):WithTop ℤ):=by rw [eq,lift,neg_neg];exact hd.symm
  let j:s.carrier≃ₜs.image:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isEmbedding.toHomeomorph
  have one:=on_every_conformally_filled_unmarked_original_punctured_torus_every_pole_of_the_true_fixed_spiral_height_has_degree_exactly_one s rfl j (fun _=>rfl) normal hS E he mu fixed G gm np ord real
  have order:meromorphicOrderAt H 0=((-1:ℤ):WithTop ℤ):=by rw [←eq,ord,one];norm_num
  have md:deriv H=ᶠ[𝓝[≠] (0:ℂ)] paperChartDirectionalHeight N E.coord v:=data.mono fun _ p=>p.2.deriv
  rw [←meromorphicOrderAt_congr md]
  exact meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) order
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nonzero_physical_directional_height_differential_extending_meromorphically_in_any_genuine_puncture_chart_of_an_unmarked_original_surface_has_a_pole_of_order_exactly_two
