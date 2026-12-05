import TwoAxisHelicoid.PaperEveryRemoteMaterialPointWithLargeCurvatureHasAQuantitativeExcursionInEveryDirectionInsideTheSameExtrinsicBallComponentAtEverySufficientScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem every_concentrating_secondary_zoom_at_a_remote_original_mark_has_material_at_each_prescribed_positive_height_in_every_unit_direction_with_radius_proportional_to_that_height :
    ∃C>0,∀(s:PaperSurface)(l:Ultrafilter ℕ){a t:ℕ→ℝ},(∀i,0<a i)→(∀i,0<t i)→
    Tendsto a (l:Filter ℕ) (𝓝 0)→Tendsto t (l:Filter ℕ) (𝓝 0)→∀(p:ℕ→s.carrier){w:E3},w≠0 →
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (a i/t i)
    let Z:=fun i (u:s.carrier)=>coordinateToEuclidean (Y i u)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>t i*κ i (p i)) (l:Filter ℕ) atTop→
    ∀n:E3,‖n‖=1→∀h>0,∃(v:ℕ→s.carrier)(y:E3),‖y‖≤C*h ∧ inner ℝ n y=h ∧
      Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 y) ∧ ∀ᶠ i in (l:Filter ℕ),inner ℝ n (Z i (v i))=h ∧
        v i∈connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) (t i*(C*h))) (p i) := by
  classical
  obtain ⟨β,bp,all⟩:=at_every_remote_material_mark_of_high_curvature_the_same_component_of_one_spatial_ball_reaches_a_fixed_positive_fraction_of_its_radius_in_every_direction
  refine ⟨β⁻¹,inv_pos.mpr bp,?_⟩
  intro s l a t ap tp az tz p w nz X Y Z κ ow grow n unit h hp
  obtain ⟨D,_,gain⟩:=all s
  let R:=β⁻¹*h
  have rp:0<R:=mul_pos (inv_pos.mpr bp) hp
  have zero:Tendsto (fun i=>a i*D+t i*R) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using (az.mul_const D).add (tz.mul_const R)
  have rex(i:ℕ)(q:s.carrier):Z i q=(t i)⁻¹ • (X i q-X i (p i)):=by
    dsimp only [Z,X,Y,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  let P:=fun i (q:s.carrier)=>inner ℝ n (Z i q)=h ∧ q∈connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) (t i*R)) (p i)
  have hits:∀ᶠ i in (l:Filter ℕ),∃q:s.carrier,P i q:=by
    filter_upwards [zero.eventually_lt ow.norm (norm_pos_iff.mpr nz),grow.eventually_gt_atTop (8/R)] with i far large
    have tr:=mul_pos (tp i) rp
    have high:8/(t i*R)<κ i (p i):=by
      apply (div_lt_iff₀ tr).mpr
      have v:=(div_lt_iff₀ rp).mp large
      nlinarith only [v]
    obtain ⟨u,component,level⟩:=gain (ap i) tr (p i) far.le high n unit
    let V:=connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) (t i*R)) (p i)
    have pm:p i∈V:=mem_connectedComponentIn (mem_ball_self tr)
    let H:=fun q:s.carrier=>inner ℝ n (Z i q)
    have xc:Continuous (X i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    have cf:Continuous H:=by
      have zc:Continuous (Z i):=by rw [show Z i=fun q=>(t i)⁻¹ • (X i q-X i (p i)) from funext (rex i)];exact (continuous_const (y:=(t i)⁻¹)).smul (xc.sub continuous_const)
      exact continuous_const.inner zc
    have le:H (p i)≤h:=by simpa only [H,rex,sub_self,smul_zero,inner_zero_right] using hp.le
    have ge:h≤H u:=by
      change h≤ inner ℝ n (Z i u)
      rw [rex,real_inner_smul_right,←div_eq_inv_mul,le_div_iff₀ (tp i),real_inner_comm]
      convert level using 1
      dsimp only [R];field_simp
    obtain ⟨v,vm,eq⟩:=(show IsPreconnected V from isPreconnected_connectedComponentIn).intermediate_value pm component cf.continuousOn (show h∈Icc (H (p i)) (H u) from ⟨le,ge⟩)
    exact ⟨v,eq,vm⟩
  let v:=fun i=>if f:∃q:s.carrier,P i q then f.choose else p i
  have data:∀ᶠ i in (l:Filter ℕ),P i (v i):=hits.mono (fun i ex=>by simpa only [v,dite_eq_left ex] using ex.choose_spec)
  have bounded:closedBall (0:E3) R∈l.map (fun i=>Z i (v i)):=by
    change ∀ᶠ i in (l:Filter ℕ),Z i (v i)∈closedBall 0 R
    filter_upwards [data] with i hit
    have ib:X i (v i)∈ball (X i (p i)) (t i*R):=(connectedComponentIn_subset ((X i) ⁻¹' ball (X i (p i)) (t i*R)) (p i)) hit.2
    have near:=mem_ball.mp ib
    rw [mem_closedBall_zero_iff,rex,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp i)).le,←dist_eq_norm,←div_eq_inv_mul,div_le_iff₀ (tp i)]
    linarith only [near,mul_comm (t i) R]
  obtain ⟨y,ym,lim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (l.map (fun i=>Z i (v i))) bounded
  have cv:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 y):=lim
  refine ⟨v,y,mem_closedBall_zero_iff.mp ym,?_,cv,data⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.inner cv) (tendsto_const_nhds.congr' (data.mono (fun i d=>d.1.symm)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_concentrating_secondary_zoom_at_a_remote_original_mark_has_material_at_each_prescribed_positive_height_in_every_unit_direction_with_radius_proportional_to_that_height
