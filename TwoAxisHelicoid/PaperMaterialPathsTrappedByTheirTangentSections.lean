import TwoAxisHelicoid.PaperOriginalTransverseProjectionProper
import TwoAxisHelicoid.MinimalCurvatureProjectionSection
import Mathlib.Topology.Connected.Clopen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold unitInterval

/-- Lift uniqueness only needs local injectivity at points of the known
section. It imposes no hypothesis at other points of the competing path. -/
theorem continuous_lifts_agree_from_injectivity_near_one_lift
    {A M V:Type*}[TopologicalSpace A][PreconnectedSpace A][TopologicalSpace M][T2Space M]
    {G:M→V}{f g:A→M}(fc:Continuous f)(gc:Continuous g)(eq:∀a,G (f a)=G (g a))
    (localInj:∀a,∃U∈𝓝 (f a),InjOn G U)(x:A)(hx:f x=g x):f=g:=by
  let S:Set A:={z|f z=g z}
  have c:IsClosed S:=isClosed_eq fc gc
  have o:IsOpen S:=isOpen_iff_mem_nhds.mpr (by
    intro z hz
    obtain ⟨U,nb,inj⟩:=localInj z
    have h:f z=g z:=hz
    filter_upwards [fc.continuousAt nb,gc.continuousAt (h ▸ nb)] with y fy gy
    exact inj fy gy (eq y))
  have all:S=univ:=(show IsClopen S from ⟨c,o⟩).eq_univ ⟨x,hx⟩
  exact funext (fun z=>show z∈S from all ▸ mem_univ z)

/-- Every bounded continuous curve from the center of an actual tangent
section stays on its graph as long as its projection stays in the disk. -/
theorem true_tangent_section_traps_all_continuous_material_paths
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a)(p:s.carrier){m:E3}(un:‖m‖=1){T:ℝ}
    (f:E3→s.carrier)(center:f 0=p)(cont:ContinuousOn f (ball 0 T)):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun q=>a • X q
    (∀u∈ball 0 T,inner ℝ u m=0→
      fixedNormalProjection m (Y (f u)-Y p)=u ∧ 0 < |inner ℝ m (N (X (f u)))|)→
    ∀γ:C(unitInterval,s.carrier),γ 0=p→(∀t,dist (Y (γ t)) (Y p)<T)→
    ∀t:unitInterval,∃u∈ball 0 T,inner ℝ u m=0 ∧ f u=γ t:=by
  intro X Y sectionData γ init room
  let P:=fixedNormalProjection m
  let L:=concentrationPlaneProjection un
  let G:=L ∘ X
  let u:=fun t:unitInterval=>P (Y (γ t)-Y p)
  have yc:Continuous Y:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul a
  have uc:Continuous u:=P.continuous.comp ((yc.comp γ.continuous).sub continuous_const)
  have inDisk(t:unitInterval):u t∈ball 0 T:=by
    apply mem_ball_zero_iff.mpr
    rw [show u t=projectedTangentVelocity (Y (γ t)-Y p) m from fixedNormalProjection_apply _ _]
    exact (projectedTangentVelocity_norm_le _ un).trans_lt (by simpa only [dist_eq_norm] using room t)
  have ort(t:unitInterval):inner ℝ (u t) m=0:=by
    rw [show u t=projectedTangentVelocity (Y (γ t)-Y p) m from fixedNormalProjection_apply _ _]
    exact projectedTangentVelocity_orthogonal _ un
  have comp(v:E3):L (P v)=L v:=by
    rw [show P v=projectedTangentVelocity v m from fixedNormalProjection_apply _ _,projectedTangentVelocity,map_sub,map_smul,
      show L m=0 from (concentrationPlaneProjection_properties un).2.1,smul_zero,sub_zero]
  have same(t:unitInterval):G (f (u t))=G (γ t):=by
    have E:=congrArg L (sectionData _ (inDisk t) (ort t)).1
    change L (P (Y (f (u t))-Y p))=L (P (Y (γ t)-Y p)) at E
    rw [comp,comp,map_sub,map_sub,sub_left_inj] at E
    change L (a • X (f (u t)))=L (a • X (γ t)) at E
    rw [map_smul,map_smul] at E
    exact smul_right_injective ℂ ap.ne' E
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have localInj(t:unitInterval):∃U∈𝓝 (f (u t)),InjOn G U:=by
    let w:=f (u t)
    let δ:=|inner ℝ m (N (X w))|
    have dp:0<δ:=(sectionData _ (inDisk t) (ort t)).2
    let C:=1+1/δ
    have cp:0≤C:=by dsimp [C];positivity
    have charts:=scaled_original_surface_smooth_normal_chart s orth (show (0:ℝ)<1 from zero_lt_one) w
    simp only [one_smul] at charts
    obtain ⟨⟨b,ins,agrees⟩,_⟩:=transverse_physical_chart_has_bounded_inverse X L (chartAt ℂ w)
      (mem_chart_source ℂ w) isOpen_univ (mem_univ w) cp (charts.1.of_le (by simp)) charts.2.1
      (fun v=>uniform_transverse_tangent_projection_bound un (unit w) dp le_rfl _ (charts.2.2 v))
    refine ⟨b.source,b.open_source.mem_nhds ins,?_⟩
    intro x hx y hy eq
    exact b.injOn hx hy ((agrees hx).symm.trans (eq.trans (agrees hy)))
  have equal:=continuous_lifts_agree_from_injectivity_near_one_lift (cont.comp_continuous uc inDisk) γ.continuous same localInj 0
    (by simp only [Function.comp_apply,u,init,sub_self,map_zero,center])
  exact fun t=>⟨u t,inDisk t,ort t,congrFun equal t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_lifts_agree_from_injectivity_near_one_lift
#print axioms TwoAxisHelicoid.Paper.true_tangent_section_traps_all_continuous_material_paths
