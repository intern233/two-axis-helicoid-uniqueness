import TwoAxisHelicoid.PaperUniformRawLimitPlaques
import TwoAxisHelicoid.PaperQuantitativeProjectedDiskCoverage
import TwoAxisHelicoid.PaperNearbyAllLimitTangentProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem BlowdownRegularAtlas.nearby_limit_leaf_hits_central_normal_line
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (hx:x∈L \ P):
    let n:=euclideanUnitChartNormal (A.patches x hx).position 0
    ∃r:ℝ,0<r ∧ ∀y∈L∩ball x r,∃t:ℝ,|t|≤161*dist y x ∧ x+t • n∈A.leaf y:=by
  intro n
  have un:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨p,d,b,pp,dp,bp,patch⟩:=A.uniform_raw_limit_plaques_at_regular_point finer hx (regular x hx.2) hits outside
  obtain ⟨e,ep,tilt⟩:=A.all_nearby_limit_tangents_are_transverse finer regular hits outside hx
  obtain ⟨U,Up,sd⟩:=Metric.mem_nhds_iff.mp (A.closedS.isOpen_compl.mem_nhds hx.2)
  obtain ⟨π,nonexp,lower,ker⟩:=complex_projection_normal_plane_estimates n un
  have πn:‖π‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v=>by simpa only [one_mul] using nonexp v)
  let r:=min (min p e) (min U ((b/8)*d))
  have rp:0<r:=lt_min (lt_min pp ep) (lt_min Up (by positivity))
  refine ⟨r,rp,?_⟩
  intro y hy
  have disty:=mem_ball.mp hy.2
  have yp:dist y x<p:=disty.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ye:dist y x<e:=disty.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have yu:dist y x<U:=disty.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have yd:dist y x<(b/8)*d:=disty.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have yr:y∈L \ P:=⟨hy.1,sd (mem_ball.mpr yu)⟩
  obtain ⟨Q,all,speed⟩:=patch y ⟨hy.1,mem_ball.mpr yp⟩
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=π ∘ Y
  have center:Y 0=y:=Q.center
  have z0:(0:ℂ)∈closedBall (0:ℂ) d:=mem_closedBall_self dp.le
  have q0:(0:ℂ)∈ball (0:ℂ) (1/4096):=mem_ball_self (by norm_num)
  have dx:fderiv ℝ Y 0=coordinateToEuclidean.comp (fderiv ℝ Q.position 0):=
    (coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 q0).differentiableAt.hasFDerivAt).fderiv
  have deriv(z:ℂ)(hz:z∈closedBall (0:ℂ) d):HasFDerivAt F (π.comp (fderiv ℝ Y z)) z:=π.hasFDerivAt.comp z (all z hz).2.2.1.hasFDerivAt
  have low(v:ℂ):b/4*‖v‖≤‖fderiv ℝ F 0 v‖:=by
    have tan:fderiv ℝ Q.position 0 v∈A.tangentPlane y:=by
      rw [←A.tangentPlane_eq_of_patch yr Q q0 Q.center];exact ⟨v,rfl⟩
    have sl:=tilt y yr ye _ tan
    have sl':|inner ℝ (fderiv ℝ Y 0 v) n|≤‖fderiv ℝ Y 0 v‖/4:=by rw [dx];exact sl
    have l:=lower (fderiv ℝ Y 0 v)
    rw [(deriv 0 z0).fderiv,ContinuousLinearMap.comp_apply]
    have vel:b/2*‖v‖≤‖fderiv ℝ Y 0 v‖:=speed v
    nlinarith only [sl',l,vel,mul_nonneg bp.le (norm_nonneg v)]
  have small(z:ℂ)(hz:z∈closedBall (0:ℂ) d):‖fderiv ℝ F z-fderiv ℝ F 0‖≤b/32:=by
    rw [(deriv z hz).fderiv,(deriv 0 z0).fderiv,←ContinuousLinearMap.comp_sub]
    have a:=π.opNorm_comp_le (fderiv ℝ Y z-fderiv ℝ Y 0)
    exact a.trans ((mul_le_mul_of_nonneg_right πn (norm_nonneg _)).trans (by rw [one_mul];exact (all z hz).2.2.2))
  have prox:dist (π x) (F 0)≤dist y x:=by
    change dist (π x) (π (Y 0))≤_
    rw [center,dist_eq_norm,←map_sub,dist_comm y x,dist_eq_norm]
    exact nonexp _
  obtain ⟨z,close,hit⟩:=quantitative_projected_disk_coverage bp (fun w hw=>(deriv w hw).differentiableAt) low small (π x) (prox.trans_lt yd)
  have close':‖z‖≤8/b*dist y x:=close.trans (mul_le_mul_of_nonneg_left prox (by positivity))
  have zd:z∈closedBall (0:ℂ) d:=by
    apply mem_closedBall_zero_iff.mpr
    apply close'.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ bp]
    nlinarith only [yd]
  have eq:π (Y z-x)=0:=by rw [map_sub];exact sub_eq_zero.mpr hit
  obtain ⟨t,et⟩:=(ker _).mp eq
  change t • n=Y z-x at et
  have pos:x+t • n=Y z:=by rw [et];abel
  have tn:|t|=dist (Y z) x:=by rw [dist_eq_norm,←et,norm_smul,Real.norm_eq_abs,un,mul_one]
  refine ⟨t,?_,pos.symm ▸ (all z zd).1⟩
  rw [tn]
  have dz:dist (Y z) y≤20*b*‖z‖:=(all z zd).2.1
  have est:=mul_le_mul_of_nonneg_left close' (by positivity:0≤20*b)
  have cancel:20*b*(8/b*dist y x)=160*dist y x:=by field_simp;ring
  rw [cancel] at est
  linarith only [dz,est,dist_triangle (Y z) y x]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nearby_limit_leaf_hits_central_normal_line
