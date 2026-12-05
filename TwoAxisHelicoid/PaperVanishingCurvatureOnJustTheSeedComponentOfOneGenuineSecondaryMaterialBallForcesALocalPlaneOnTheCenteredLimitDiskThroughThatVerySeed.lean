import TwoAxisHelicoid.PaperVanishingCurvatureInOnePointedMaterialWindowForcesAConstantTangentPlaneOnAnActualOpenMinimalDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- A material ball in which the normalized original curvatures vanish along the same
ultrafilter forces one true open centered limiting chart to have constant tangent plane. -/
theorem CenteredOriginalLimitDisk.locally_parallel_tangents_of_curvature_decay_only_on_the_same_centered_material_ball_component
    {s:PaperSurface}{q:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q a l)
    (ap:∀i,0<a i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){R:ℝ}(rp:0<R)
    (flat:∀η>0,∀ᶠ i in (l:Filter ℕ),∀w∈connectedComponentIn
      ((fun p=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i) p)) ⁻¹' ball (coordinateToEuclidean (Q.position 0)) R) (Q.parameter i 0),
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
  let Y:=fun p=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i) p)
  let U:=Y ⁻¹' ball (coordinateToEuclidean (Q.position 0)) R
  have cont:ContinuousOn γ (Icc (0:ℝ) 1):=by
    apply (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (ap i)).isEmbedding).continuousOn_iff.mpr
    exact fun t ht=>(hp z hz t ht).2.1.continuousAt.continuousWithinAt
  have base:Q.parameter i 0∈γ '' Icc (0:ℝ) 1:=⟨0,⟨le_rfl,zero_le_one⟩,by simp [γ]⟩
  have inside:γ '' Icc (0:ℝ) 1⊆U:=fun _ ⟨u,hu,eq⟩=>eq ▸ (hp z hz u hu).1
  have visit(t:ℝ)(ht:t∈Icc (0:ℝ) 1):γ t∈connectedComponentIn U (Q.parameter i 0):=
    (isPreconnected_Icc.image γ cont).subset_connectedComponentIn base inside (mem_image_of_mem _ ht)
  have h:=original_scaled_curve_normal_variation s normal (ap i) (γ:=γ) bp.le (fun t ht=>by
    simpa only [X,γ,centeredCurvatureDilation,Function.comp_apply,map_smul,map_sub,smul_sub,sub_add_cancel] using der t ht)
    (fun t ht=>(small _ (visit t ht)).le) (fun t ht=>(hp z hz t ht).2.2)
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
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.locally_parallel_tangents_of_curvature_decay_only_on_the_same_centered_material_ball_component
