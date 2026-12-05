import TwoAxisHelicoid.PaperEveryRegularTransverseProjectedLoopWithTwoDistinctOrderedEndpointsOnOneProperlyEmbeddedSmoothPlaneDomainHasAnotherCrossingOfThatSameSurfaceStrictlyBetweenThem
import TwoAxisHelicoid.PaperBetweenTwoSameSignTransverseCrossingsOfAnyTrueOriginalSurfaceThereIsAnOppositelyOrientedOrTangentMaterialPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Filter Complex InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold
/-- The actual normal at the interior companion has vertical component of opposite sign or zero relative to the normal of the starting oriented sheet. -/
theorem a_genuine_transverse_vertical_return_on_a_proper_embedded_plane_domain_forces_an_internal_fiber_crossing_with_oppositely_oriented_or_tangent_actual_unit_normal
    (Ω:TopologicalSpace.Opens ℂ)(Y:ℂ→Fin 3→ℝ)
    (emb:IsClosedEmbedding (fun z:Ω=>Y z))
    (reg:∀z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z))
    {n:E3}(un:‖n‖=1)(γ:C(unitInterval,Ω)):
    let X:=fun z:ℂ=>coordinateToEuclidean (Y z)
    let P:=concentrationPlaneProjection un
    let H:=innerSL ℝ n
    (∀t,Injective (fderiv ℝ (P ∘ X) (γ t)))→P (X (γ 0))=P (X (γ 1))→
      H (X (γ 0))<H (X (γ 1))→
      ∃w:Ω,P (X w)=P (X (γ 0)) ∧ H (X w)∈Ioo (H (X (γ 0))) (H (X (γ 1))) ∧
        (inner ℝ n (euclideanUnitChartNormal Y (γ 0)))*(inner ℝ n (euclideanUnitChartNormal Y w))≤0:=by
  classical
  intro X P H transverse eq ord
  let Y':Ω→Fin 3→ℝ:=fun z=>Y z
  let N:Ω→E3:=fun z=>euclideanUnitChartNormal Y z
  have germ(p:Ω)(z:ℂ)(hz:z∈(chartAt ℂ p).target):
      (Y' ∘ (chartAt ℂ p).symm)=ᶠ[𝓝 z]Y:=by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz] with w hw
    exact congrArg Y ((chartAt ℂ p).right_inv hw)
  have inDom(p:Ω)(z:ℂ)(hz:z∈(chartAt ℂ p).target):z∈Ω:=
    (chartAt ℂ p).right_inv hz ▸ ((chartAt ℂ p).symm z).property
  have regs(p:Ω):RegularImmersionChart Y' (chartAt ℂ p):=by
    intro z hz
    exact ⟨(reg z (inDom _ _ hz)).1.congr_of_eventuallyEq (germ _ _ hz),by rw [(germ _ _ hz).fderiv_eq];exact (reg z (inDom _ _ hz)).2⟩
  have cn:Continuous N:=continuous_iff_continuousAt.mpr (fun z=>((euclideanUnitChartNormal_contDiffAt ((reg z z.property).1.of_le (by norm_num)) (reg z z.property).2).continuousAt.comp continuous_subtype_val.continuousAt))
  have normEq(p:Ω):euclideanUnitChartNormal (Y' ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=N p:=by
    have atP:(chartAt ℂ p) p∈(chartAt ℂ p).target:=(chartAt ℂ p).map_source (mem_chart_source ℂ p)
    change euclideanUnitChartNormal _ p.val=euclideanUnitChartNormal Y p.val
    have fd:fderiv ℝ (Y' ∘ (chartAt ℂ p).symm) p.val=fderiv ℝ Y p.val:=(germ p p.val atP).fderiv_eq
    simp only [euclideanUnitChartNormal,surfaceTangentCross,fd]
  have normal(p:Ω):TubeUnitNormalAt Y' p (N p):=normEq p ▸ tubeUnitNormalAt_chart (regs p) (mem_chart_source ℂ p)
  have pn:P n=0:=(concentrationPlaneProjection_properties un).2.1
  have nzero:n≠0:=fun e=>by rw [e,norm_zero] at un;norm_num at un
  have nz(t:unitInterval):inner ℝ n (N (γ t))≠0:=by
    let p:=γ t
    let e:=chartAt ℂ p
    have hz:e p∈e.target:=e.map_source (mem_chart_source ℂ p)
    intro zero
    have tan:n∈chartEuclideanTangent Y' e (e p):=(chartEuclideanTangent_iff_unitNormal ((regs p) _ hz).2 n).mpr (normEq p ▸ zero)
    obtain ⟨v,hv⟩:=tan
    change coordinateToEuclidean (fderiv ℝ (Y' ∘ e.symm) (e p) v)=n at hv
    rw [(germ p _ hz).fderiv_eq] at hv
    have d:(fderiv ℝ (P ∘ X) p)=P.comp (coordinateToEuclidean.comp (fderiv ℝ Y p)):=by
      exact (P.hasFDerivAt.comp _ (coordinateToEuclidean.hasFDerivAt.comp _ ((reg p p.property).1.differentiableAt (by simp)).hasFDerivAt)).fderiv
    have zv:fderiv ℝ (P ∘ X) p v=fderiv ℝ (P ∘ X) p 0:=by
      rw [map_zero,d];change P (coordinateToEuclidean (fderiv ℝ Y p v))=0
      exact (congrArg P hv).trans pn
    have vz:v=0:=transverse t zv
    exact nzero (by simpa only [vz,map_zero] using hv.symm)
  let f:=fun t:unitInterval=>inner ℝ n (N (γ t))
  have fc:Continuous f:=continuous_const.inner (cn.comp γ.continuous)
  have signs:(0<f 0 ∧ 0<f 1) ∨ (f 0<0 ∧ f 1<0):=by
    rcases lt_or_gt_of_ne (nz 0) with l|r
    · right;refine ⟨l,?_⟩
      by_contra! bad
      obtain ⟨t,ht⟩:=intermediate_value_univ (f:=f) 0 1 fc (show (0:ℝ)∈Icc (f 0) (f 1) from ⟨l.le,bad⟩)
      exact nz t ht
    · left;refine ⟨r,?_⟩
      by_contra! bad
      obtain ⟨t,ht⟩:=intermediate_value_univ (f:=f) 1 0 fc (show (0:ℝ)∈Icc (f 1) (f 0) from ⟨bad,r.le⟩)
      exact nz t ht
  let p:=γ 0
  let q:=γ 1
  let h:=H (X q)-H (X p)
  have hp:0<h:=sub_pos.mpr ord
  have chord:X q-X p=h • n:=sub_eq_iff_eq_add.mpr ((a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (X q) (X p) eq.symm).trans (add_comm _ _))
  have jn:Joined p q:=⟨{toContinuousMap:=γ,source':=rfl,target':=rfl}⟩
  have get:{t:ℝ|t∈Ioo 0 1 ∧ ∃w:Ω,X w=X p+t • (X q-X p) ∧ f 0*(inner ℝ n (N w))≤0}.Nonempty:=by
    rcases signs with ⟨l,r⟩|⟨l,r⟩
    · have sl:0 < inner ℝ (X q-X p) (N p):=by rw [chord,real_inner_smul_left];exact mul_pos hp l
      have sr:0 < inner ℝ (X q-X p) (N q):=by rw [chord,real_inner_smul_left];exact mul_pos hp r
      obtain ⟨t,ht,w,hw,opp⟩:=same_positive_crossings_of_a_proper_oriented_material_surface_force_a_nonpositive_crossing_in_between emb regs cn normal p q jn sl sr
      change inner ℝ (X q-X p) (N w)≤0 at opp
      rw [chord,real_inner_smul_left] at opp
      exact ⟨t,ht,w,hw,mul_nonpos_of_nonneg_of_nonpos l.le (nonpos_of_mul_nonpos_right opp hp)⟩
    · have ch:X p-X q=-(h • n):=by rw [←chord];abel
      have sl:0 < inner ℝ (X p-X q) (N p):=by rw [ch,inner_neg_left,real_inner_smul_left];exact neg_pos.mpr (mul_neg_of_pos_of_neg hp l)
      have sr:0 < inner ℝ (X p-X q) (N q):=by rw [ch,inner_neg_left,real_inner_smul_left];exact neg_pos.mpr (mul_neg_of_pos_of_neg hp r)
      obtain ⟨t,ht,w,hw,opp⟩:=same_positive_crossings_of_a_proper_oriented_material_surface_force_a_nonpositive_crossing_in_between emb regs cn normal q p jn.symm sr sl
      change inner ℝ (X p-X q) (N w)≤0 at opp
      rw [ch,inner_neg_left,real_inner_smul_left] at opp
      have nw:0 ≤ inner ℝ n (N w):=nonneg_of_mul_nonneg_right (neg_nonpos.mp opp) hp
      refine ⟨1-t,⟨sub_pos.mpr ht.2,by linarith only [ht.1]⟩,w,?_,mul_nonpos_of_nonpos_of_nonneg l.le nw⟩
      change X w=X q+t • (X p-X q) at hw
      rw [hw,sub_smul,one_smul,smul_sub,smul_sub];abel
  obtain ⟨t,ht,w,hw,opp⟩:=get
  refine ⟨w,?_,?_,opp⟩
  · rw [hw,chord,P.map_add,P.map_smul,P.map_smul,pn,smul_zero,smul_zero,add_zero]
  · have nn:H n=1:=by change inner ℝ n n=1;rw [real_inner_self_eq_norm_sq,un,one_pow]
    rw [hw,chord,H.map_add,H.map_smul,H.map_smul,nn,smul_eq_mul,smul_eq_mul,mul_one]
    constructor <;>dsimp [h] at * <;>nlinarith only [ht.1,ht.2,ord,mul_pos ht.1 hp,mul_lt_of_lt_one_left hp ht.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_transverse_vertical_return_on_a_proper_embedded_plane_domain_forces_an_internal_fiber_crossing_with_oppositely_oriented_or_tangent_actual_unit_normal

