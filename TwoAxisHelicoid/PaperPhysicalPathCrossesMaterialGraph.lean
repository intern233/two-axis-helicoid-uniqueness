import TwoAxisHelicoid.MinimalCurvatureProjectionSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold unitInterval
open scoped Topology RealInnerProductSpace
/-- A projected disk with uniformly small height error intersects every
bounded path crossing its two cap heights. -/
theorem physical_path_crosses_projected_material_disk
    {M:Type*} [TopologicalSpace M] (Y:M→SurfaceEuclideanSpace) (yc:Continuous Y)
    {o p:M} (γ:Path o p) (n:SurfaceEuclideanSpace) (un:‖n‖=1)
    {T η:ℝ} (f:SurfaceEuclideanSpace→M)(cont:ContinuousOn f (ball 0 T))
    (graph:∀u∈ball 0 T,inner ℝ u n=0→
      dist (Y (f u)) (n+u)<η ∧ fixedNormalProjection n (Y (f u)-n)=u)
    (room:∀t:unitInterval,‖Y (γ t)-n‖<T)
    (initial:inner ℝ (Y o) n≤1-η) (final:1+η≤ inner ℝ (Y p) n):
    ∃t:unitInterval,∃u∈ball 0 T,inner ℝ u n=0 ∧ Y (γ t)=Y (f u):=by
  let Z:=Y ∘ γ
  let u:=fun t:unitInterval=>fixedNormalProjection n (Z t-n)
  have zc:Continuous Z:=yc.comp γ.continuous
  have uc:Continuous u:=(fixedNormalProjection n).continuous.comp (zc.sub continuous_const)
  have ballU(t:unitInterval):u t∈ball 0 T:=by
    apply mem_ball_zero_iff.mpr
    rw [show u t=projectedTangentVelocity (Z t-n) n from fixedNormalProjection_apply _ _]
    exact (projectedTangentVelocity_norm_le _ un).trans_lt (room t)
  have ort(t:unitInterval):inner ℝ (u t) n=0:=by
    rw [show u t=projectedTangentVelocity (Z t-n) n from fixedNormalProjection_apply _ _]
    exact projectedTangentVelocity_orthogonal _ un
  let G:=fun t:unitInterval=>Y (f (u t))
  have gc:Continuous G:=yc.comp (cont.comp_continuous uc ballU)
  have herr(t:unitInterval):|inner ℝ (G t) n-1|<η:=by
    have diff:inner ℝ (G t-(n+u t)) n=inner ℝ (G t) n-1:=by rw [inner_sub_left,inner_add_left,ort,add_zero,real_inner_self_eq_norm_sq,un,one_pow]
    rw [←diff]
    have near:dist (G t) (n+u t)<η:=(graph (u t) (ballU t) (ort t)).1
    exact (abs_real_inner_le_norm _ _).trans_lt (by rwa [un,mul_one,←dist_eq_norm])
  have init:inner ℝ (Z 0) n≤ inner ℝ (G 0) n:=by
    have h:=abs_lt.mp (herr 0)
    have eq:Z 0=Y o:=congrArg Y γ.source
    rw [eq];linarith only [h.1,initial]
  have fin:inner ℝ (G 1) n≤ inner ℝ (Z 1) n:=by
    have h:=abs_lt.mp (herr 1)
    have eq:Z 1=Y p:=congrArg Y γ.target
    rw [eq];linarith only [h.2,final]
  obtain ⟨t,h⟩:=intermediate_value_univ₂ (zc.inner continuous_const) (gc.inner continuous_const) init fin
  have pr:(fixedNormalProjection n) (G t-n)=fixedNormalProjection n (Z t-n):=(graph _ (ballU t) (ort t)).2
  simp only [fixedNormalProjection_apply,projectedTangentVelocity,inner_sub_left] at pr
  rw [h] at pr
  exact ⟨t,u t,ballU t,ort t,(sub_left_inj.mp (sub_left_inj.mp pr)).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_path_crosses_projected_material_disk
