import TwoAxisHelicoid.PaperEachFirstMergerUnconditionallyHasARegularUnitCurvatureVariationalCoreAnIntrinsicallyEscapingPositiveCurvedSpatialMarkAndOneAccessibleStrictlyLowerGenuineSingularityWhoseStrongCoresCarryEveryMacroscopicSpiralInTheSameOneSidedBall
import TwoAxisHelicoid.PaperAtAnExactUnitCurvatureMaterialOriginVanishingPositiveHeightCurvatureProductsOnOneFixedIntrinsicBallForceActualSecondaryCurvatureConcentrationAtTheOriginItself
set_option maxHeartbeats 1050000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A same-filter diagonal in the variational weights forces the actual
unit curvature material mark to coincide spatially with a genuine
secondary singularity. The separated positive curved mark escapes
every finite normalized intrinsic window. -/
theorem every_first_merger_admits_a_vanishing_weight_sequence_whose_exactly_unit_curvature_material_origin_is_itself_a_genuine_secondary_singularity_and_has_an_intrinsically_escaping_positive_curved_mark_in_one_bounded_window
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p q:ℕ→s.carrier)(e R:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto R (D.l:Filter ℕ) atTop ∧
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧ (0:E3)∈S ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i)→inner ℝ (X i u) n≤(R i)⁻¹) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i/c i)→h i u*κ i u≤e i) ∧
    (∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (R i/c i)) ∧
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
    ∃y:E3,0< inner ℝ y n ∧ Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y) ∧
      (∃δ>0,∀ᶠ i in (D.l:Filter ℕ),δ≤(c i)⁻¹*κ i (q i)) ∧
      (y∈S ∨ ∃ζ>0,∀z∈S,ζ≤|inner ℝ z n-inner ℝ y n|) := by
  classical
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,A₀,sp,T,tp,d,dp,_,_,all⟩:=every_first_merger_unconditionally_has_a_regular_unit_curvature_variational_core_an_escaping_positive_curved_spatial_mark_and_a_fixed_lower_singularity_whose_accessible_strong_cores_carry_all_macroscopic_spirals_in_the_same_one_sided_ball D flat normal
  let H:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<H k:=by dsimp only [H];positivity
  let A:=fun k:ℕ=>A₀/(H k+1)
  have ap(k:ℕ):0<A k:=div_pos sp (by dsimp only [H];positivity)
  have asmall(k:ℕ):A k<A₀:=by apply div_lt_self sp;dsimp only [H];linarith only [Nat.cast_nonneg (α:=ℝ) k]
  let Good:=fun k i (p q:s.carrier)=>
    dist (X i p) w<(H k)⁻¹ ∧ H k<κ i p ∧
    ‖κ i p • (X i q-X i p)‖≤T ∧ d< inner ℝ (κ i p • (X i q-X i p)) n ∧ A₀<(inner ℝ (X i q-X i p) n)*κ i q ∧
    A₀/T≤(κ i p)⁻¹*κ i q ∧
    (∀u:s.carrier,HasShortPhysicalPath (X i) p u (H k)→inner ℝ (X i u) n≤(H k)⁻¹) ∧
    ∀u:s.carrier,HasShortPhysicalPath (X i) p u (H k/κ i p)→(inner ℝ (X i u-X i p) n)*κ i u≤A k
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃p q,Good k i p q:=by
    obtain ⟨p,q,pw,pc,law,found,_,⟨_,_,_,_,curv,_⟩,R,rg,roof,_⟩:=all (A k) (ap k) (asmall k)
    filter_upwards [pw.eventually (ball_mem_nhds w (inv_pos.mpr (hp k))),pc.eventually_gt_atTop (H k),law (H k) (hp k) (A k) (ap k),found,curv,roof,rg.eventually_gt_atTop (2*H k)] with i close high bar pts curved lid ample
    refine ⟨p i,q i,close,high,pts.1,pts.2.1,pts.2.2,curved,?_,?_⟩
    · intro u path
      have positive:=hp k
      exact (lid u (path.mono (by linarith only [ample]))).trans (inv_anti₀ positive (by linarith only [positive,ample]))
    · intro u path
      simpa only [sub_self,zero_div,add_zero] using bar u path
  obtain ⟨j,jg,ok⟩:=diverging_diagonal_of_eventually_each D.finer (fun k i=>∃p q,Good k i p q) each
  let pair:=fun i=>if yes:∃p q,Good (j i) i p q then (yes.choose,yes.choose_spec.choose) else (core,core)
  let p:=fun i=>(pair i).1
  let q:=fun i=>(pair i).2
  have event:∀ᶠ i in (D.l:Filter ℕ),Good (j i) i (p i) (q i):=ok.mono fun i yes=>by simpa only [p,q,pair,dite_eq_left yes] using yes.choose_spec.choose_spec
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  let R:=fun i=>H (j i)
  let e:=fun i=>A (j i)
  have rg:Tendsto R (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (j i:ℝ)≤R i by dsimp only [R,H];linarith))
    exact tendsto_natCast_atTop_atTop.comp jg
  have ez:Tendsto e (D.l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i=>(show R i≤R i+1 by linarith)) rg)
  have pw:Tendsto o (D.l:Filter ℕ) (𝓝 w):=tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _=>dist_nonneg) (event.mono fun _ f=>f.1.le) (tendsto_inv_atTop_zero.comp rg))
  have grow:Tendsto c (D.l:Filter ℕ) atTop:=tendsto_atTop_mono' _ (event.mono fun _ f=>f.2.1.le) rg
  have roof:=event.mono fun _ f=>f.2.2.2.2.2.2.1
  have law:=event.mono fun _ f=>f.2.2.2.2.2.2.2
  have singular:=( vanishing_positive_height_curvature_products_on_one_fixed_true_intrinsic_window_at_an_exact_unit_curvature_material_mark_force_genuine_secondary_curvature_concentration_at_the_origin_itself s D.l a D.marks.positive p cn.1 normal (R:=1) zero_lt_one ez grow (by
    filter_upwards [law,rg.eventually_ge_atTop 1,grow.eventually_gt_atTop 0] with i cap room ci u path
    exact cap u (path.mono (div_le_div_of_nonneg_right room ci.le))))
  have outside:∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (R i/c i):=by
    filter_upwards [event,law] with i f bar path
    exact ((asmall (j i)).trans f.2.2.2.2.1).not_ge (bar _ path)
  have escape(M:ℝ)(_mp:0<M):∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i):=by
    filter_upwards [event,law,rg.eventually_ge_atTop M,grow.eventually_gt_atTop 0] with i f bar size ci path
    exact ((asmall (j i)).trans f.2.2.2.2.1).not_ge (bar _ (path.mono (div_le_div_of_nonneg_right size ci.le)))
  obtain ⟨y,_,cy⟩:=(isCompact_closedBall (0:E3) T).ultrafilter_le_nhds' (D.l.map (fun i=>Z i (q i))) (show ∀ᶠ i in (D.l:Filter ℕ),Z i (q i)∈closedBall 0 T from event.mono fun _ f=>mem_closedBall_zero_iff.mpr f.2.2.1)
  have here:Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y):=cy
  have hi:d≤ inner ℝ y n:=ge_of_tendsto (here.inner (tendsto_const_nhds (x:=n))) (event.mono fun _ f=>f.2.2.2.1.le)
  have curved:∀ᶠ i in (D.l:Filter ℕ),A₀/T≤(c i)⁻¹*κ i (q i):=event.mono fun _ f=>f.2.2.2.2.2.1
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have alternative:=(any_material_mark_with_persistent_secondary_curvature_either_hits_the_unique_singularity_at_its_height_or_lies_in_an_entire_open_horizontal_slab_of_regular_heights D nz wh cn normal p q grow pw here ⟨A₀/T,div_pos sp tp,curved⟩).2
  exact ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,grow,singular,roof,law,outside,escape,y,dp.trans_le hi,here,⟨A₀/T,div_pos sp tp,curved⟩,alternative⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_admits_a_vanishing_weight_sequence_whose_exactly_unit_curvature_material_origin_is_itself_a_genuine_secondary_singularity_and_has_an_intrinsically_escaping_positive_curved_mark_in_one_bounded_window
