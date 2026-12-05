import TwoAxisHelicoid.PaperOneNonfillableOriginalSurfaceCarriesASingleCofinalLinearHolomorphicFamilyOfAllDirectionalExactHeightsWithInfiniteFibersThroughoutEveryPlane
import TwoAxisHelicoid.PaperAnyFiniteMultiplicityOfTheActualComplexFiberOnAnOpenConnectedCollarSurvivesAllSmallDirectionalPerturbationsWithItsPhysicalWitnessesUniformlyBounded
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology
open scoped Topology RealInnerProductSpace
namespace OriginalSphereCountingCollar
variable {M:Set E3}(B:OriginalSphereCountingCollar M)
theorem analytic_height(m:E3):AnalyticOnNhd ℂ (directionalComplexHeightOnOriginalCollar B.W m) B.region:=by
  intro z hz
  exact Finset.univ.analyticAt_fun_sum (fun k _=>analyticAt_const.mul (B.analytic k z hz))
theorem directional_height_is_locally_uniform {ι:Type*}(L:Filter ι)(m:ι→E3)(v:E3)(mv:Tendsto m L (𝓝 v))
    (K:Set ℂ)(ck:IsCompact K)(sub:K⊆B.region)(ε:ℝ)(ep:0<ε):
    ∀ᶠ i in L,∀z∈K,‖directionalComplexHeightOnOriginalCollar B.W (m i) z-directionalComplexHeightOnOriginalCollar B.W v z‖<ε:=by
  choose D bd using fun k=>ck.exists_bound_of_continuousOn ((B.analytic k).continuousOn.mono sub)
  have near(k:Fin 3):∀ᶠ i in L,|(m i) k-v k| *(|D k|+1)<ε/4:=by
    have T:Tendsto (fun i=>(m i) k-v k) L (𝓝 0):=by simpa using (((_root_.PiLp.continuous_apply 2 _ k).tendsto v).comp mv).sub_const (v k)
    have N:=T.abs.mul_const (|D k|+1)
    simpa only [abs_zero,zero_mul] using N.eventually_lt_const (by simp only [abs_zero,zero_mul];positivity : |(0:ℝ)| *(|D k|+1)<ε/4)
  filter_upwards [eventually_all.mpr near] with i close
  intro z hz
  unfold directionalComplexHeightOnOriginalCollar
  rw [←Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _) _
  have per(k:Fin 3):‖((m i) k:ℂ)*B.W k z-(v k:ℂ)*B.W k z‖≤ε/4:=by
    rw [←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((bd k z hz).trans (by linarith only [le_abs_self (D k)])) (abs_nonneg _)).trans (close k).le
  calc ∑k:Fin 3,‖((m i) k:ℂ)*B.W k z-(v k:ℂ)*B.W k z‖≤∑_k:Fin 3,ε/4:=Finset.sum_le_sum (fun k _=>per k)
       _<ε:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];linarith
theorem each_unit_direction_in_one_actual_nonfillable_collar_has_only_countably_many_exceptional_real_fibers_and_each_entire_high_plane_level_is_physically_proper
    (closed:IsClosed M)(m:E3)(unit:‖m‖=1):
    let Ω:=B.region
    let F:=directionalComplexHeightOnOriginalCollar B.W m
    let u:Ω→ℝ:=fun z=>(F z).re
    let v:Ω→ℝ:=fun z=>(F z).im
    (∃E:Set ℝ,E.Countable ∧ ∀c∉E,∀z:u ⁻¹' {c},IsLocalHomeomorphOn (fun q=>(u q,v q)) {z.val}) ∧
      ∀c:ℝ,B.bound < c → IsProperMap (fun p:u ⁻¹' {c}=>B.X p.val.val):=by
  intro Ω F u v
  have any(c:ℝ):∃z:Ω,u z=c:=by
    obtain ⟨y,inf⟩:=B.exact_fibers m unit c
    obtain ⟨w,hw,eq⟩:=inf.nonempty
    refine ⟨⟨w,hw⟩,?_⟩
    change (directionalComplexHeightOnOriginalCollar B.W m w).re=c
    rw [eq];simp
  let _ : PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp B.connected_region
  let _ : Nonempty Ω:=⟨(any 0).choose⟩
  let e:=B.open_region.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:Ω→ℂ)
  have coords:HasSignedHolomorphicHeightCharts u v:=by
    intro p
    refine ⟨e,1,mem_univ p,Or.inl rfl,?_⟩
    have eql:(intrinsicComplexHeightPair u v 1) ∘ e.symm=ᶠ[𝓝 (p:ℂ)]F:=by
      filter_upwards [B.open_region.mem_nhds p.property] with w hw
      have back:(e.symm w:ℂ)=w:=B.open_region.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (Subtype.val:Ω→ℂ) ⟨⟨w,hw⟩,rfl⟩
      change (((F (e.symm w)).re:ℝ):ℂ)+I*(((1:ℝ)*(F (e.symm w)).im:ℝ):ℂ)=F w
      rw [back,one_mul,mul_comm I,re_add_im]
    exact (B.analytic_height m p p.property).congr eql.symm
  obtain ⟨p,hp⟩:=any 0
  obtain ⟨q,hq⟩:=any 1
  obtain ⟨A,ac,reg⟩:=coords.countable_critical_values ⟨p,q,by rw [hp,hq];norm_num⟩
  refine ⟨⟨A,ac,fun c ce z=>reg c ce z.val z.property⟩,?_⟩
  intro c high
  let L:=u ⁻¹' {c}
  let g(p:L):E3:=B.X p.val.val
  have em:IsEmbedding g:=B.embedding.comp Topology.IsEmbedding.subtypeVal
  have eq:range g=M∩(fun p:E3=>inner ℝ p m) ⁻¹' {c}:=by
    ext a
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨B.inside _ z.val.property,(B.physical m _ z.val.property).symm.trans z.property⟩
    · rintro ⟨am,lev⟩
      change inner ℝ a m=c at lev
      have small:c≤‖a‖:=by simpa only [lev,unit,mul_one] using real_inner_le_norm a m
      obtain ⟨w,wu,eq⟩:=B.outer a am (high.trans_le small)
      have wc:u ⟨w,wu⟩=c:=(B.physical m w wu).trans (by rw [eq,lev])
      exact ⟨⟨⟨w,wu⟩,wc⟩,eq⟩
  exact (show IsClosedEmbedding g from ⟨em,by rw [eq];exact closed.inter (isClosed_singleton.preimage (continuous_id.inner continuous_const))⟩).isProperMap
end OriginalSphereCountingCollar
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSphereCountingCollar.each_unit_direction_in_one_actual_nonfillable_collar_has_only_countably_many_exceptional_real_fibers_and_each_entire_high_plane_level_is_physically_proper
