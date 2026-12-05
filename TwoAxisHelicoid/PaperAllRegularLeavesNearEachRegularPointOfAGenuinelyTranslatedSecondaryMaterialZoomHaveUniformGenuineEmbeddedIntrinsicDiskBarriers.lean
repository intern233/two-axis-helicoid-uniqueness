import TwoAxisHelicoid.PaperEveryGenuineMaterialCenteredSecondaryZoomCarriesARegularMinimalLeafAtlasOnItsActualSpaceTraceOffExactlyItsTrueCurvatureConcentrations
import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem all_secondary_regular_leaves_near_each_spatially_curvature_regular_point_of_the_translated_material_have_a_uniform_intrinsic_disk_barrier
    {s:PaperSurface}{centers:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S:Set E3}(A:SecondaryBlowdownAtlas s centers b l S (secondaryMaterialTrace s centers b l))
    {x:E3}(ns:x∉S):
    let Y:=fun i=>centeredCurvatureDilation s.position (centers i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R→surfaceCurvatureScale (Y i) v≤B) →
    ∃η>0,∃d>0,∃c>0,d<1/4096 ∧ ∀y∈secondaryMaterialTrace s centers b l,dist y x<η →
      ∃Q:SecondaryRegularPatch s centers b l (secondaryMaterialTrace s centers b l) y,
        (∀z∈closedBall (0:ℂ) d,coordinateToEuclidean (Q.position z)∈A.leaf y) ∧
        ∀z∈closedBall (0:ℂ) d,c*dist z 0≤dist (coordinateToEuclidean (Q.position z)) y:=by
  classical
  intro Y Z window
  obtain ⟨R,rp,B,win⟩:=window
  obtain ⟨T,tp,off⟩:=Metric.mem_nhds_iff.mp (A.closedS.isOpen_compl.mem_nhds ns)
  let η:=min R T/4
  have ηp:0<η:=div_pos (lt_min rp tp) (by norm_num)
  have eR:4*η≤R:=by dsimp only [η];linarith only [min_le_left R T]
  have eT:4*η≤T:=by dsimp only [η];linarith only [min_le_right R T]
  obtain ⟨δ,δp,δmax,windows⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  obtain ⟨μ,mp,disks⟩:=windows η ηp B
  let C:=μ⁻¹*20
  have Cp:0<C:=mul_pos (inv_pos.mpr mp) (by norm_num)
  let d:=min (δ/2) (η/(4*C))
  have dp:0<d:=lt_min (half_pos δp) (div_pos ηp (by positivity))
  have dδ:d<δ:=(min_le_left _ _).trans_lt (half_lt_self δp)
  have twice:2*d≤δ:=by linarith only [(min_le_left (δ/2) (η/(4*C)))]
  have size:C*(2*d)≤η:=by
    have le:d≤η/(4*C):=min_le_right _ _
    nlinarith only [(le_div_iff₀ (by positivity:0<4*C)).mp le,ηp]
  refine ⟨η,ηp,d,dp,μ⁻¹/4,by positivity,dδ.trans δmax,?_⟩
  intro y yl near
  obtain ⟨f,fl,fs⟩:=eventually_hit_metric_balls_admit_convergent_choice finer (fun i=>range (Z i)) y (by
    intro e ep
    filter_upwards [yl (ball y e) (ball_mem_nhds y ep)] with i ⟨v,inRange,small⟩
    exact ⟨v,inRange,by simpa only [dist_comm] using mem_ball.mp small⟩)
  let p:=fun i=>if a:f i∈range (Z i) then a.choose else centers i
  have cv:Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y):=fl.congr' (fs.mono (fun i fi=>by dsimp [p];rw [dite_eq_left fi];exact fi.choose_spec.symm))
  have lim:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 y.ofLp):=surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp cv
  obtain ⟨Q,rQ,center,bi,_⟩:=disks s l centers p b lim (by
    filter_upwards [win,Metric.tendsto_nhds.mp cv η ηp] with i cap pn
    refine ⟨A.positive i,?_⟩
    intro u ub
    change dist (Z i u) (Z i (p i))<η at ub
    apply cap
    linarith only [ub,pn,near,eR,ηp,dist_triangle (Z i u) (Z i (p i)) y,dist_triangle (Z i u) y x])
  let P:SecondaryRegularPatch s centers b l (secondaryMaterialTrace s centers b l) y:={
    disk:=Q,reparam:=ContinuousLinearEquiv.refl ℂ ℂ,maps:=by intro z hz;rw [rQ];exact hz,
    atCenter:=congrArg coordinateToEuclidean center,within:=Q.position_mem_secondaryMaterialTrace}
  have sm2:ball (0:ℂ) (2*d)⊆closedBall 0 δ:=ball_subset_closedBall.trans (closedBall_subset_closedBall twice)
  have dom:ball (0:ℂ) (2*d)⊆ball 0 (1/4096):=sm2.trans (closedBall_subset_ball δmax)
  have reg(z:ℂ)(hz:z∈ball (0:ℂ) (2*d)):coordinateToEuclidean (P.position z)∈secondaryMaterialTrace s centers b l\S:=by
    refine ⟨P.in_limit z (dom hz),off (mem_ball.mpr ?_)⟩
    have up:= (bi z (sm2 hz) 0 (mem_closedBall_self δp.le)).2
    change dist (coordinateToEuclidean (P.position z)) (coordinateToEuclidean (P.position 0))≤μ⁻¹*(20*dist z 0) at up
    rw [P.center,←mul_assoc] at up
    have bd:=mul_le_mul_of_nonneg_left (mem_ball.mp hz).le Cp.le
    linarith only [near,up,bd,size,eT,ηp,dist_triangle (coordinateToEuclidean (P.position z)) y x]
  have all:=A.leaf_patch_connected_stays_in_leaf (A.mem_leaf_self y) P isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self (mul_pos (by norm_num:0<(2:ℝ)) dp)) dom reg
  have inner:closedBall (0:ℂ) d⊆ball 0 (2*d):=closedBall_subset_ball (by linarith only [dp])
  refine ⟨P,fun z hz=>all z (inner hz),?_⟩
  intro z hz
  have h:=(bi z (sm2 (inner hz)) 0 (mem_closedBall_self δp.le)).1
  change μ⁻¹*(dist z 0/4)≤dist (coordinateToEuclidean (P.position z)) (coordinateToEuclidean (P.position 0)) at h
  rw [P.center] at h
  linarith only [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_secondary_regular_leaves_near_each_spatially_curvature_regular_point_of_the_translated_material_have_a_uniform_intrinsic_disk_barrier
