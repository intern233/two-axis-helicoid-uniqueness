import TwoAxisHelicoid.PaperTheGenuineSignedCMFrameOfAnyActualColumnPreservesTheClosedMinimalImmersionAndItsTrueGlobalNormalHasSignedOriginalVerticalComponent
import TwoAxisHelicoid.PaperReversingThePhysicalVerticalAndPolarAngleByAGenuineCartesianHalfTurnPreservesCompleteOrderedCMBandsAndTheirCenteredInnerTwoValuedGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_ambient_half_turn_of_a_complete_original_colding_minicozzi_band_preserves_proper_minimality_and_transports_every_true_unit_normal_to_the_opposite_signed_pole
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M](Y:M→Fin 3→ℝ)(emb:IsClosedEmbedding Y)
    (reg:∀q,RegularImmersionChart Y (chartAt ℂ q))(min:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (n:M→E3)(nc:Continuous n)(units:∀q,TubeUnitNormalAt Y q (n q)):
    let Z:=halfTurnX ∘ Y
    IsClosedEmbedding Z ∧ (∀q,RegularImmersionChart Z (chartAt ℂ q)) ∧
      (∀q,coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) ∧
      ∃n':M→E3,Continuous n' ∧ (∀q,TubeUnitNormalAt Z q (n' q)) ∧
        (∀q,n' q 2= -n q 2) ∧ (∀q,‖coordinateToEuclidean (Z q)‖=‖coordinateToEuclidean (Y q)‖) ∧
        ∀q:M,∀r φ h:ℝ,Z q=otherHalfBandMap (r,φ,h) → Y q=otherHalfBandMap (r,-φ,-h):=by
  intro Z
  have base:=cm1_orthogonal_affine_preserves_minimal_surface emb reg min halfTurnX_linEquiv halfTurnX_linEquiv_dot 0
  have eq:(fun q=>0+halfTurnX_linEquiv (Y q))=Z:=funext (fun q=>zero_add _)
  rw [eq] at base
  refine ⟨base.1,base.2.1,base.2.2.1,halfTurnX_E3 ∘ n,halfTurnX_E3.continuous.comp nc,?_,fun _=>rfl,fun q=>halfTurnX_E3.norm_map _,?_⟩
  · intro q
    obtain ⟨un,χ,regular,qs,orth⟩:=units q
    have reg':RegularImmersionChart Z χ:=by
      intro w hw
      obtain ⟨sm,inj⟩:=regular w hw
      refine ⟨halfTurnX_linEquiv.contDiff.contDiffAt.comp w sm,?_⟩
      change Injective (fderiv ℝ (halfTurnX_linEquiv ∘ (Y ∘ χ.symm)) w)
      rw [halfTurnX_linEquiv.comp_fderiv];exact halfTurnX_linEquiv.injective.comp inj
    refine ⟨(halfTurnX_E3.norm_map _).trans un,χ,reg',qs,?_⟩
    intro v
    have eq':coordinateToEuclidean ∘ (Z ∘ χ.symm)=halfTurnX_E3.toContinuousLinearEquiv ∘ (coordinateToEuclidean ∘ (Y ∘ χ.symm)):=rfl
    rw [eq',halfTurnX_E3.toContinuousLinearEquiv.comp_fderiv]
    exact (halfTurnX_E3.inner_map_map _ _).trans (orth v)
  · intro q r φ h val
    have z':halfTurnX (Z q)=Y q:=halfTurnX_linEquiv.left_inv _
    have form:halfTurnX (otherHalfBandMap (r,φ,h))=otherHalfBandMap (r,-φ,-h):=by
      simpa only [Nat.cast_zero,zero_mul,zero_sub] using the_horizontal_cartesian_half_turn_of_a_colding_minicozzi_band_map_reverses_its_height_and_reflects_its_angle_in_any_integral_full_turn 0 r φ h
    exact z'.symm.trans ((congrArg halfTurnX val).trans form)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_ambient_half_turn_of_a_complete_original_colding_minicozzi_band_preserves_proper_minimality_and_transports_every_true_unit_normal_to_the_opposite_signed_pole
