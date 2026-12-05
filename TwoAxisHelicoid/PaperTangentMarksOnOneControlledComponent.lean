import TwoAxisHelicoid.MinimalCurvatureProjectionSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace
/-- The actual radial lifts stay in the marked connected component and hence
only need its curvature bound. Their physical error from the tangent plane
is quadratic in distance. -/
theorem one_component_curvature_gives_quadratically_flat_tangent_marks
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} (emb:IsClosedEmbedding Y)
    (reg:∀q,RegularImmersionChart Y (chartAt ℂ q)) (minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {N:M→SurfaceEuclideanSpace} (cont:Continuous N) (unit:∀q,‖N q‖=1)
    (perp:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (p:M) {B r:ℝ} (bp:0≤B) (rp:0<r) (angle:4*B*r≤1/4)
    (curv:∀q∈connectedComponentIn ((coordinateToEuclidean ∘ Y) ⁻¹' closedBall (coordinateToEuclidean (Y p)) (4*r)) p,surfaceCurvatureScale Y q≤B):
    let X:=coordinateToEuclidean ∘ Y
    let V:=connectedComponentIn (X ⁻¹' closedBall (X p) (4*r)) p
    ∃f:SurfaceEuclideanSpace→M,f 0=p ∧ ContinuousOn f (ball 0 r) ∧ ∀u∈ball 0 r,inner ℝ u (N p)=0→
      f u∈V ∧ dist (X (f u)) (X p+u)≤16*B*‖u‖^2 ∧ ‖N (f u)-N p‖≤4*B*‖u‖ ∧ fixedNormalProjection (N p) (X (f u)-X p)=u:=by
  intro X V
  obtain ⟨γ,start,der,travel,endpoint⟩:=minimal_normal_radial_lifts emb reg minimal cont unit perp p rp
  have physical:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp emb.isEmbedding
  have atzero:γ 0 1=p:=by
    apply physical.injective
    exact dist_le_zero.mp (by simpa only [norm_zero,mul_zero,zero_mul] using travel 0 1 (right_mem_Icc.mpr zero_le_one))
  refine ⟨fun u=>γ u 1,atzero,endpoint,?_⟩
  intro u hu tu
  let v:=fun t:ℝ=>normalPlaneLift (N p) (N (γ u t)) u
  have small:‖u‖<r:=by simpa only [mem_ball,dist_zero_right] using hu
  have hd(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (X ∘ γ u) (v t) t:=der u t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have speed(t:ℝ):‖v t‖≤4*‖u‖:=((normalPlaneLift (N p) (N (γ u t))).le_opNorm u).trans (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le (unit p) (unit _)) (norm_nonneg _))
  have path:ContinuousOn (γ u) (Icc (0:ℝ) 1):=fun t ht=>(physical.isInducing.continuousAt_iff.mpr (hd t ht).continuousAt).continuousWithinAt
  have same(t:ℝ)(ht:t∈Icc (0:ℝ) 1):γ u t∈V:=by
    have pc:=isPreconnected_Icc.image (γ u) path
    apply pc.subset_connectedComponentIn ⟨0,left_mem_Icc.mpr zero_le_one,start u⟩ _ ⟨t,ht,rfl⟩
    rintro _ ⟨y,hy,rfl⟩
    change dist (X (γ u y)) (X p)≤4*r
    exact (travel u y hy).trans ((mul_le_of_le_one_right (by positivity) hy.2).trans (mul_le_mul_of_nonneg_left small.le (by norm_num)))
  have clos(t:ℝ)(ht:t∈Icc (0:ℝ) 1):‖N (γ u t)-N p‖≤4*B*‖u‖:=by
    have est:=minimal_normal_curve_variation emb.isEmbedding reg minimal cont unit perp bp hd (fun y hy=>curv _ (same y hy)) (fun y _=>speed y) t ht
    rw [start] at est
    exact (est.trans (mul_le_of_le_one_right (by positivity) ht.2)).trans (by ring_nf;exact le_rfl)
  have bound(t:ℝ)(ht:t∈Icc (0:ℝ) 1):‖v t-u‖≤16*B*‖u‖^2:=by
    have cutoff:=unit_normal_close_implies_lift_cutoff (unit p) ((clos t ht).trans ((mul_le_mul_of_nonneg_left small.le (by positivity : 0≤4*B)).trans angle))
    have pr:projectedTangentVelocity (v t) (N p)=u:=normalPlaneLift_projects_to_reference (unit p) tu cutoff
    have eq:v t-u=inner ℝ (v t) (N p) • N p:=by change v t-inner ℝ (v t) (N p) • N p=u at pr;rw [←pr];abel
    have ip:inner ℝ (v t) (N p)=inner ℝ (v t) (N p-N (γ u t)):=by rw [inner_sub_right,normalPlaneLift_tangent,sub_zero]
    calc
      _=|inner ℝ (v t) (N p)|:=by rw [eq,norm_smul,Real.norm_eq_abs,unit,mul_one]
      _≤‖v t‖*‖N p-N (γ u t)‖:=ip ▸ abs_real_inner_le_norm _ _
      _≤(4*‖u‖)*(4*B*‖u‖):=mul_le_mul (speed t) (by rw [norm_sub_rev];exact clos t ht) (norm_nonneg _) (by positivity)
      _=_:=by ring
  let f:=fun t:ℝ=>X (γ u t)-t • u
  have fder(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt f (v t-u) t:=by
    simpa only [f,Function.comp_def,id_eq,one_smul] using (hd t ht).fun_sub ((hasDerivAt_id t).smul_const u)
  have err:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht=>(fder t ht).hasDerivWithinAt) (fun t ht=>bound t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [f,start,one_smul,zero_smul,sub_zero,mul_one] at err
  let P:=fixedNormalProjection (N p)
  have pd(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (P ∘ X ∘ γ u) u t:=by
    have d:=P.hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have eq:P (v t)=u:=by
      rw [show P=fixedNormalProjection (N p) from rfl,fixedNormalProjection_apply]
      exact normalPlaneLift_projects_to_reference (unit p) tu (unit_normal_close_implies_lift_cutoff (unit p) ((clos t ht).trans ((mul_le_mul_of_nonneg_left small.le (by positivity : 0≤4*B)).trans angle)))
    rwa [eq] at d
  have z(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (fun t:ℝ=>P (X (γ u t))-t • u) 0 t:=by simpa only [Function.comp_def,id_eq,one_smul,sub_self] using (pd t ht).fun_sub ((hasDerivAt_id t).smul_const u)
  have fixed:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht=>(z t ht).hasDerivWithinAt) (C:=0) (fun _ _=>by simp) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [start,one_smul,zero_smul,sub_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at fixed
  refine ⟨same 1 (right_mem_Icc.mpr zero_le_one),?_,clos 1 (right_mem_Icc.mpr zero_le_one),?_⟩
  · rw [dist_eq_norm,show X (γ u 1)-(X p+u)=X (γ u 1)-u-X p by abel];exact err
  · rw [map_sub];exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp fixed).trans (add_comm _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_component_curvature_gives_quadratically_flat_tangent_marks

