import TwoAxisHelicoid.PaperActualCenteredMinimalLimitChartsHaveUniformlyControlledOriginalRadialArcsInEverySpatialNeighborhood
import TwoAxisHelicoid.PaperVanishingCurvatureInOriginalPlaques
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Pointwise limits of the original unit normals annihilate the actual derivatives of
a centered material limit disk. Centers are allowed to diverge before translation. -/
theorem CenteredOriginalLimitDisk.centered_derivative_perpendicular
    {s:PaperSurface}{q:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q a l)
    (ap:∀i,0<a i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {z:ℂ}(hz:z∈ball 0 Q.radius){m:E3}
    (conv:Tendsto (fun i=>N (coordinateToEuclidean (s.position (Q.parameter i z)))) (l:Filter ℕ) (𝓝 m)):
    ∀v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ Q.position z v)) m=0:=by
  intro v
  let Z:=fun i=>centeredCurvatureDilation s.position (q i) (a i) ∘ Q.parameter i
  let U:=fun i=>coordinateToEuclidean (fderiv ℝ (Z i) z v)
  have lim:Tendsto U (l:Filter ℕ) (𝓝 (coordinateToEuclidean (fderiv ℝ Q.position z v))):=by
    have ev:Continuous (fun t:ℂ→L[ℝ](Fin 3→ℝ)=>t v):=continuous_id.clm_apply continuous_const
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (ev.continuousAt.tendsto.comp (Q.derivatives.tendsto_at hz))
  have orth(i:ℕ):inner ℝ (U i) (N (coordinateToEuclidean (s.position (Q.parameter i z))))=0:=by
    let X:=fun t=>coordinateToEuclidean (s.position (Q.parameter i t))
    let D:=coordinateToEuclidean.comp (fderiv ℝ (Z i) z)
    have der:HasFDerivAt X ((a i)⁻¹ • D) z:=by
      have h:=(((coordinateToEuclidean.hasFDerivAt.comp z (Q.differentiable i z hz).hasFDerivAt).const_smul (a i)⁻¹).add_const (coordinateToEuclidean (s.position (q i))))
      simpa only [D,Z,X,Pi.smul_apply,Function.comp_def,centeredCurvatureDilation,map_smul,map_sub,smul_smul,inv_mul_cancel₀ (ap i).ne',one_smul,sub_add_cancel] using h
    have o:=normal.perpendicular X z _ der (.of_forall fun t=>⟨Q.parameter i t,rfl⟩) v
    change inner ℝ ((a i)⁻¹ • U i) _=0 at o
    rw [real_inner_smul_left] at o
    exact (mul_eq_zero.mp o).resolve_left (inv_ne_zero (ap i).ne')
  exact tendsto_nhds_unique (lim.inner conv) (tendsto_const_nhds.congr' (.of_forall fun i=>(orth i).symm))

/-- A material ball in which the normalized original curvatures vanish along the same
ultrafilter forces one true open centered limiting chart to have constant tangent plane. -/
theorem CenteredOriginalLimitDisk.locally_parallel_tangents_of_centered_curvature_decay
    {s:PaperSurface}{q:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q a l)
    (ap:∀i,0<a i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){R:ℝ}(rp:0<R)
    (flat:∀η>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i) w)) (coordinateToEuclidean (Q.position 0))<R →
      surfaceCurvatureScale (fun x=>a i • s.position x) w < η):
    ∃m:E3,‖m‖=1 ∧ ∃d>0,d<Q.radius ∧ ∀z∈ball (0:ℂ) d,∀v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ Q.position z v)) m=0:=by
  let X:=coordinateToEuclidean ∘ s.position
  let v:=fun i=>N (X (Q.parameter i 0))
  obtain ⟨m,un,cv⟩:=norm_one_field_ultrafilter_limit l v (fun i=>normal.unit _ (mem_range_self _))
  obtain ⟨d,K,dp,db,kp,paths⟩:=Q.recentered_original_radial_subpaths_in_ball rp
  refine ⟨m,un,d,dp,db,?_⟩
  intro z hz
  apply Q.centered_derivative_perpendicular ap normal (ball_subset_ball db.le hz)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let B:=ε/(2*K)
  have bp:0<B:=div_pos ep (by positivity)
  filter_upwards [paths,flat B bp,(Metric.tendsto_nhds.mp cv) _ (half_pos ep)] with i hp small near
  let γ:=fun t:ℝ=>Q.parameter i (t • z)
  have der(t:ℝ)(ht:t∈Icc (0:ℝ) 1):=
    ((hp z hz t ht).2.1.add_const (a i • X (q i)))
  have h:=original_scaled_curve_normal_variation s normal (ap i) (γ:=γ) bp.le (fun t ht=>by
    simpa only [X,γ,centeredCurvatureDilation,Function.comp_apply,map_smul,map_sub,smul_sub,sub_add_cancel] using der t ht)
    (fun t ht=>(small _ (hp z hz t ht).1).le) (fun t ht=>(hp z hz t ht).2.2)
  change ‖N (X (Q.parameter i ((1:ℝ) • z)))-N (X (Q.parameter i ((0:ℝ) • z)))‖≤B*K at h
  rw [one_smul,zero_smul,←dist_eq_norm] at h
  have eq:B*K=ε/2:=by dsimp [B];field_simp [kp.ne']
  rw [eq] at h
  have tri:=dist_triangle (N (X (Q.parameter i z))) (v i) m
  change dist (N (X (Q.parameter i 0))) m<ε/2 at near
  dsimp only [v] at tri
  change dist (N (X (Q.parameter i z))) m<ε
  linarith only [tri,h,near]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.centered_derivative_perpendicular
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.locally_parallel_tangents_of_centered_curvature_decay
