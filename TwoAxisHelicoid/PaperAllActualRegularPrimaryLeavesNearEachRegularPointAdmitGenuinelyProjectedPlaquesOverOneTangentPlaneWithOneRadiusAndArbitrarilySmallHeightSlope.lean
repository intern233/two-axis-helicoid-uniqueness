import TwoAxisHelicoid.PaperEveryBilipschitzSpatialDiskWhoseTangentsAreCloseToAFixedPlaneAdmitsAQuantitativeGenuineInverseGraphWithSmallHeightSlopeOnOneUniformDiskThroughItsCenter
import TwoAxisHelicoid.PaperAboveAnyBasalRegularHeightGapTheEntireClosedPositivePrimarySupportIsLeafSaturatedAndEveryActualPlaqueInOnePuncturedBallAtItsNonzeroCentralContactIsARegularEmbeddedMinimalPlaqueOfThatClosedSupport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
structure ActualTangentGraphPlaque {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L)(n:E3)(un:‖n‖=1)(B:Set ℂ)(y:E3) where
  patch : ActualRegularLimitPatch s a l L y
  radius : ℝ
  pos : 0<radius
  small : radius<1/4096
  sectionMap : C(B,ℂ)
  interior : ∀z,sectionMap z∈ball (0:ℂ) radius
  inverse : ∀z,concentrationPlaneProjection un (coordinateToEuclidean (patch.position (sectionMap z)))=z.val
  injective : InjOn (concentrationPlaneProjection un ∘ coordinateToEuclidean ∘ patch.position) (ball (0:ℂ) radius)
  projectedDerivativeInjective : ∀z∈ball (0:ℂ) radius,Injective (fderiv ℝ (concentrationPlaneProjection un ∘ coordinateToEuclidean ∘ patch.position) z)
  member : ∀z∈ball (0:ℂ) radius,coordinateToEuclidean (patch.position z)∈A.leaf y

def ActualTangentGraphPlaque.space {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L}{n:E3}{un:‖n‖=1}{B:Set ℂ}{y:E3}
    (G:ActualTangentGraphPlaque A n un B y)(z:B):E3:=coordinateToEuclidean (G.patch.position (G.sectionMap z))

theorem all_actual_regular_primary_leaves_near_every_regular_point_admit_true_plaque_graphs_over_its_one_tangent_plane_with_a_common_disk_radius_and_arbitrarily_small_height_lipschitz_constant
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {x:E3}(xr:x∈D.L\D.P){k:ℝ}(kp:0<k):
    let n:=euclideanUnitChartNormal (D.atlas.patches x xr).position 0
    ∃un:‖n‖=1,∃η>0,∃(b:ℝ)(bp:0<b),∀y∈D.L,dist y x<η→
      let P:=concentrationPlaneProjection un
      ∃G:ActualTangentGraphPlaque D.atlas n un (ball (P y) b) y,
        G.sectionMap ⟨P y,mem_ball_self bp⟩=0 ∧
        ∀u v,|inner ℝ n (G.space u)-inner ℝ n (G.space v)|≤k*dist u.val v.val:=by
  intro n
  have un:‖n‖=1:=euclideanUnitChartNormal_unit ((D.atlas.patches x xr).regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨η,R,c,C,ep,Rp,Rsm,cp,Cp,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas xr.2 (D.regular x xr.2) D.hits D.outside
  let σ₀:=min 1 k*(c/(2*C))
  let σ:=min σ₀ (1/4)
  have minpos:=lt_min (by norm_num:0<(1:ℝ)) kp
  have s0:0<σ₀:=mul_pos minpos (div_pos cp (by positivity))
  have sp:0<σ:=lt_min s0 (by norm_num)
  have s4:σ≤1/4:=min_le_right _ _
  have value:σ*C ≤ min 1 k*c/2:=calc
    _≤σ₀*C:=mul_le_mul_of_nonneg_right (min_le_left _ _) Cp.le
    _=min 1 k*c/2:=by dsimp [σ₀];field_simp
  have sigmaSmall:σ*C≤c/2:=by linarith only [value,mul_le_mul_of_nonneg_right (min_le_left 1 k) cp.le,one_mul c]
  have coeff:2*σ*C/c≤k:=by
    rw [div_le_iff₀ cp]
    nlinarith only [value,mul_le_mul_of_nonneg_right (min_le_right 1 k) cp.le]
  obtain ⟨r,rp,control⟩:=all_regular_blowdown_plaques_near_an_arbitrary_regular_point_have_arbitrarily_small_tangent_slope_over_its_true_tangent_plane D.atlas normal D.finer D.regular D.hits D.outside xr sp
  obtain ⟨t,tp,off⟩:=Metric.mem_nhds_iff.mp (D.pClosed.isOpen_compl.mem_nhds xr.2)
  let m:=min r t
  have mp:0 < m :=lt_min rp tp
  let d:=min (R/2) (m/(4*C))
  have dp:0<d:=lt_min (half_pos Rp) (div_pos mp (by positivity))
  have dR:d<R:=(min_le_left _ _).trans_lt (half_lt_self Rp)
  have size:C*d ≤ m/4:=by
    have le: d ≤ m/(4*C):=min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity:0<4*C)).mp le,show d*(4*C)=4*(C*d) by ring]
  let b:=c*d/2
  have bp:0<b:=by dsimp [b];positivity
  refine ⟨un,min η (m/4),lt_min ep (by positivity),b,bp,?_⟩
  intro y yl near P
  obtain ⟨Q,_,member,bi,_⟩:=disks y yl (near.trans_le (min_le_left _ _))
  let Y:=coordinateToEuclidean ∘ Q.position
  have ctr:Y 0=y:=Q.center
  have bd:closedBall (0:ℂ) d⊆ball 0 (1/4096):=closedBall_subset_ball (dR.trans Rsm)
  have bR:closedBall (0:ℂ) d⊆closedBall 0 R:=closedBall_subset_closedBall dR.le
  have phys(z:ℂ)(hz:z∈closedBall (0:ℂ) d):dist (Y z) x < m:=by
    have up:dist (Y z) y≤C*dist z 0:=by simpa only [ctr] using (show dist (Y z) (Y 0)≤C*dist z 0 from (bi z (bR hz) 0 (mem_closedBall_self Rp.le)).2)
    have sm:=mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) Cp.le
    linarith only [up,sm,size,near.trans_le (min_le_right _ _),dist_triangle (Y z) y x,mp]
  have dY(z:ℂ)(hz:z∈closedBall (0:ℂ) d):HasFDerivAt Y (coordinateToEuclidean.comp (fderiv ℝ Q.position z)) z:=
    coordinateToEuclidean.hasFDerivAt.comp z (Q.analytic z (bd hz)).differentiableAt.hasFDerivAt
  have slope(z:ℂ)(hz:z∈closedBall (0:ℂ) d)(v:ℂ):|inner ℝ n (fderiv ℝ Y z v)|≤σ*‖fderiv ℝ Y z v‖:=by
    have nearY:=phys z hz
    have reg:Y z∈D.L\D.P:=⟨Q.in_limit z (bd hz),off (mem_ball.mpr (nearY.trans_le (min_le_right _ _)))⟩
    have tg:=D.atlas.tangentPlane_eq_of_patch reg Q (bd hz) rfl
    have vt:fderiv ℝ Q.position z v∈D.atlas.tangentPlane (Y z):=tg ▸ ⟨v,rfl⟩
    rw [(dY z hz).fderiv,ContinuousLinearMap.comp_apply,real_inner_comm]
    exact control (Y z) reg (nearY.trans_le (min_le_left _ _)) _ vt
  obtain ⟨inj,T,h0,inverse,height⟩:=a_bilipschitz_spatial_disk_with_uniformly_small_tangent_tilt_has_a_genuine_inverse_graph_with_quantitatively_small_height_slope_on_a_uniform_projected_disk Y un dp dR cp Cp sp.le sigmaSmall bi (fun z hz=>(dY z hz).differentiableAt) slope
  let i:ball (P y) b→ball (P (Y 0)) (c*d/2):=fun z=>⟨z.val,by rw [ctr];exact z.property⟩
  have rank(z:ℂ)(hz:z∈ball (0:ℂ) d):Injective (fderiv ℝ (P ∘ Y) z):=by
    have dz:=dY z (ball_subset_closedBall hz)
    have der:=P.hasFDerivAt.comp z dz
    rw [der.fderiv]
    intro v u eq
    let W:=coordinateToEuclidean (fderiv ℝ Q.position z (v-u))
    have van:P W=0:=by
      change P (coordinateToEuclidean (fderiv ℝ Q.position z (v-u)))=0
      rw [map_sub,map_sub,map_sub,sub_eq_zero]
      exact eq
    have normW:‖W‖≤|inner ℝ n W|:=by
      have dd:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un W 0
      change concentrationPlaneProjection un W=0 at van
      simpa only [van,map_zero,dist_zero_right,norm_zero,inner_zero_right,sub_zero,zero_add] using dd
    have sl:=slope z (ball_subset_closedBall hz) (v-u)
    rw [dz.fderiv] at sl
    change |inner ℝ n W|≤σ*‖W‖ at sl
    have bound:=mul_le_mul_of_nonneg_right s4 (norm_nonneg W)
    have wz:W=0:=norm_eq_zero.mp (by linarith only [normW,sl,bound,norm_nonneg W])
    apply sub_eq_zero.mp
    apply (Q.regular z (bd (ball_subset_closedBall hz)))
    apply surfaceCartesianEquiv.symm.injective
    change coordinateToEuclidean (fderiv ℝ Q.position z (v-u))=coordinateToEuclidean (fderiv ℝ Q.position z 0)
    rw [map_zero,map_zero]
    exact wz
  let G:ActualTangentGraphPlaque D.atlas n un (ball (P y) b) y:={
    patch:=Q,radius:=d,pos:=dp,small:=dR.trans Rsm,
    sectionMap:=⟨T ∘ i,T.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩,
    interior:=fun z=>(inverse (i z)).1,inverse:=fun z=>(inverse (i z)).2,
    injective:=inj.mono ball_subset_closedBall,projectedDerivativeInjective:=rank ,member:=fun z hz=>member z (bR (ball_subset_closedBall hz))}
  refine ⟨G,?_ ,fun u v=>(height (i u) (i v)).trans (mul_le_mul_of_nonneg_right coeff dist_nonneg)⟩
  change T (i _) = 0
  convert h0 using 2
  exact Subtype.ext (congrArg P ctr.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_actual_regular_primary_leaves_near_every_regular_point_admit_true_plaque_graphs_over_its_one_tangent_plane_with_a_common_disk_radius_and_arbitrarily_small_height_lipschitz_constant
