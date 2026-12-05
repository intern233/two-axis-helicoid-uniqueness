import TwoAxisHelicoid.PaperEveryRegularPointOfEveryAffineFlatFaceOfAnActualUnmarkedRawEndHasUniformExactLeafProjectionChartsWithConjugateErrorProportionalToSeedHeightExcess
import TwoAxisHelicoid.PaperUniformExactProjectionChartsAtAnAffineFaceWithHeightExcessConjugateErrorPropagateARegularJointValueToEveryNearbyExactNormalFiber
import TwoAxisHelicoid.PaperLocalExactFiberTransportOfAConjugateAlongAFinitelyPuncturedAffinePlaneMakesItsRegularContactValuesCommonToEveryOneOfItsExactNormalFibers
import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- Every finite conjugate-height label seen at a single regular point of the bottom plane of this physical primary leaf is approached by actual points of that same leaf on every single prescribed regular vertical line. -/
theorem RawEndLimit.every_finite_joint_contact_label_of_one_actual_leaf_with_a_noncentral_affine_plane_is_revisited_on_every_prescribed_regular_exact_fiber
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}{c:ℝ}(noncentral:c≠0)(flat:IsFlatBlowdownPlane D.atlas n c)(xr:x∈D.L\D.P)(xp:c < inner ℝ x n)
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(emb:Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)))
    (ran:range (fun v:complexUnitDisk=>Z (v:ℂ))=D.atlas.leaf x)
    (geo:∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v)-c ∧ (F v).im=φ (Z v)):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-c
    let Λ:=D.atlas.leaf x
    let C:=closure ((fun y:E3=>(y,φ y)) '' Λ)
    ∀v:ℝ,(∃w∉D.P,H w=0 ∧ (w,v)∈C)→∀y∉D.P,H y=0→∃q:ℕ→E3,
        (∀i,q i∈Λ ∧ P (q i)=P y) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  intro P H Λ C v
  have positive:∀w∈Λ,0<H w:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    intro w hw
    change 0 < inner ℝ n w-c
    rw [real_inner_comm]
    exact sub_pos.mpr (all _ hw)
  have finite:(D.P∩{w:E3|H w=0}).Finite:=by
    apply Set.Subsingleton.finite
    intro w hw z hz
    by_contra ne
    have level(t:E3)(eq:H t=0):inner ℝ t n=c:=by
      rw [real_inner_comm]
      exact sub_eq_zero.mp eq
    have chord:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat hw.1 hz.1 (level w hw.2) (level z hz.2) ne
    obtain ⟨a,b,_,_,ab,hit⟩:=chord
    have eq:=congrArg (fun v:E3=>inner ℝ v n) hit
    change inner ℝ (a • w+b • z) n=inner ℝ 0 n at eq
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,level w hw.2,level z hz.2,←add_mul,ab,one_mul,inner_zero_left] at eq
    exact noncentral eq
  apply every_physical_joint_contact_label_on_a_finitely_punctured_affine_plane_with_local_transport_occurs_on_every_prescribed_regular_exact_normal_fiber flat.1 Λ D.P φ v c finite
  intro w reg height joint
  obtain ⟨η,ρ,δ,ep,rp,dp,charts⟩:=D.low_seeds_of_an_actual_leaf_at_any_regular_point_of_an_affine_flat_face_have_uniform_exact_projection_charts_preserving_the_physical_conjugate_up_to_a_quarter_of_their_height_excess flat reg xr Z F φ emb ran geo an rep
  refine ⟨ρ,rp,uniform_projection_charts_with_conjugate_error_controlled_by_affine_height_excess_propagate_joint_contacts_to_neighboring_exact_fibers flat.1 Λ φ c ep dp joint height positive ?_⟩
  intro p pl near ph low u inside
  obtain ⟨G,_,proj⟩:=charts p pl near ph low
  let b:ball (P p) ρ:=⟨u,inside⟩
  obtain ⟨land,eq,_,bound,diff⟩:=proj b
  exact ⟨G b,land,eq,bound,diff⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_finite_joint_contact_label_of_one_actual_leaf_with_a_noncentral_affine_plane_is_revisited_on_every_prescribed_regular_exact_fiber
