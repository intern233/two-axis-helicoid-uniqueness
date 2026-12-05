import TwoAxisHelicoid.PaperPhysicalComponentMeetsNormalLine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

private theorem a_short_equatorial_radial_graph_meets_the_exact_unit_sphere
    {x n:E3}(xu:‖x‖=1)(nu:‖n‖=1)(xn:inner ℝ x n=0)
    {ρ:ℝ}(rp:0<ρ)(small:ρ<1/100)(P:ℝ→E3)(cont:ContinuousOn P (Icc (-ρ) ρ))
    (form:∀s∈Icc (-ρ) ρ,∃b:ℝ,|b|<6*ρ ∧ P s=(1+s) • x+b • n):
    ∃s∈Icc (-ρ) ρ,‖P s‖=1:=by
  have rad(s b:ℝ)(eq:P s=(1+s) • x+b • n):‖P s‖^2=(1+s)^2+b^2:=by
    rw [eq,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,xn,mul_zero,mul_zero,mul_zero,add_zero,norm_smul,norm_smul,xu,nu,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have order:-ρ≤ρ:=by linarith
  obtain ⟨b,hb,eq⟩:=form (-ρ) (left_mem_Icc.mpr order)
  obtain ⟨c,_,eqc⟩:=form ρ (right_mem_Icc.mpr order)
  have low:‖P (-ρ)‖≤1:=by
    obtain ⟨neg,pos⟩:=abs_lt.mp hb
    nlinarith only [rad (-ρ) b eq,mul_nonneg (le_of_lt (show 0<6*ρ-b by linarith)) (le_of_lt (show 0<6*ρ+b by linarith)),mul_nonneg rp.le (le_of_lt (show 0< (1:ℝ)/100-ρ by linarith)),rp,norm_nonneg (P (-ρ))]
  have high:1≤‖P ρ‖:=by nlinarith only [rad ρ c eqc,norm_nonneg (P ρ),rp,sq_nonneg c,sq_nonneg ρ]
  exact intermediate_value_Icc order cont.norm ⟨low,high⟩

/-- On a true physical tangent graph through a nearby sample, a continuous
radial segment with prescribed equatorial direction crosses the unit sphere.
The crossing retains that exact longitude. -/
theorem every_sufficiently_transverse_physical_tangent_graph_near_an_equatorial_unit_point_meets_the_exact_meridian_of_that_point_on_the_exact_unit_sphere
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Y:M→Fin 3→ℝ}{N:M→E3}{p:M}{B D:ℝ}
    (G:UniformTangentGraph Y N p B D)(uN:‖N p‖=1)(emb:IsEmbedding Y)
    (reg:∀q,RegularImmersionChart Y (chartAt ℂ q))
    (perp:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (bp:0≤B){n x:E3}(un:‖n‖=1)(xu:‖x‖=1)(xn:inner ℝ x n=0)
    (angle:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ‖n-σ • N p‖≤1/4)(small:4*B*D≤1/4)
    {ρ:ℝ}(rp:0<ρ)(size:ρ<1/100)(room:8*ρ<D)(near:dist (coordinateToEuclidean (Y p)) x<ρ):
    ∃z∈ball (0:ℂ) D,∃s∈Icc (-ρ) ρ,∃b:ℝ,|b|<6*ρ ∧
      G.complexPosition uN z=(1+s) • x+b • n ∧ ‖G.complexPosition uN z‖=1 ∧
      dist (G.complexPosition uN z) x<5*ρ:=by
  let K:=normalReferencePlane n
  let o:=coordinateToEuclidean (Y p)
  obtain ⟨σ,sg,angle⟩:=angle
  obtain ⟨f,zero,chart⟩:=uniformTangentGraph_section_over_plane G uN emb reg perp bp un sg angle small (show 0<2*ρ by positivity) (by linarith)
  let g:=G.complexPosition uN ∘ f
  let U:=ball (0:K) (2*ρ)
  have orig:g 0=o:=by simp only [g,comp_apply,zero,G.complexPosition_zero,o]
  have lip(v:K)(hv:v∈U):dist (g v) o≤2*‖v‖:=by
    have op(w:K)(hw:w∈U):‖fderiv ℝ g w‖≤2:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ((chart w hw).2.2.2.2)
    have le:‖g v-g 0‖≤2*‖v-0‖:=(convex_ball (0:K) (2*ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(chart w hw).2.2.2.1.differentiableAt (by simp)) op (mem_ball_self (by positivity)) hv
    simpa only [sub_zero,orig,←dist_eq_norm] using le
  let v:=fun s:ℝ=>K.orthogonalProjectionOnto ((1+s) • x-o)
  let I:=Icc (-ρ) ρ
  have step(s:ℝ)(hs:s∈I):dist ((1+s) • x) x≤ρ:=by
    rw [dist_eq_norm,add_smul,one_smul,add_sub_cancel_left,norm_smul,xu,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr hs
  have inside(s:ℝ)(hs:s∈I):v s∈U:=by
    apply mem_ball_zero_iff.mpr
    apply (K.norm_orthogonalProjectionOnto_apply_le _).trans_lt
    rw [←dist_eq_norm]
    linarith only [dist_triangle ((1+s) • x) x o,step s hs,dist_comm x o,show dist o x<ρ from near]
  have around(s:ℝ)(hs:s∈I):dist (g (v s)) x<5*ρ:=by
    have short:=mem_ball_zero_iff.mp (inside s hs)
    linarith only [lip (v s) (inside s hs),short,dist_triangle (g (v s)) o x,show dist o x<ρ from near]
  have form(s:ℝ)(hs:s∈I):∃b:ℝ,|b|<6*ρ ∧ g (v s)=(1+s) • x+b • n:=by
    have pr:K.orthogonalProjectionOnto (g (v s)-o)=v s:=by
      simpa only [G.complexPosition_zero,g,comp_apply,o] using (chart (v s) (inside s hs)).2.1
    let w:=g (v s)-(1+s) • x
    have cut:K.orthogonalProjectionOnto w=0:=by
      rw [show w=(g (v s)-o)-((1+s) • x-o) by dsimp only [w];abel,map_sub,pr,show K.orthogonalProjectionOnto ((1+s) • x-o)=v s from rfl,sub_self]
    let b:=inner ℝ w n
    have par:w=b • n:=by
      have k:=congrArg (fun z:K=>(z:E3)) cut
      change ((normalReferencePlane n).orthogonalProjectionOnto w:E3)=0 at k
      simpa only [normalReferencePlane_projection un,fixedNormalProjection_apply,projectedTangentVelocity,sub_eq_zero] using k
    have nb:|b|=dist (g (v s)) ((1+s) • x):=by rw [dist_eq_norm,show g (v s)-(1+s) • x=w from rfl,par,norm_smul,Real.norm_eq_abs,un,mul_one]
    exact ⟨b,by rw [nb];linarith only [around s hs,dist_triangle_right (g (v s)) ((1+s) • x) x,step s hs],
      by rw [←par];dsimp only [w];abel⟩
  have vc:Continuous v:=K.orthogonalProjectionOnto.continuous.comp (((continuous_const.add continuous_id).smul continuous_const).sub continuous_const)
  have cont:ContinuousOn (g ∘ v) I:=fun s hs=>((chart (v s) (inside s hs)).2.2.2.1.continuousAt.comp vc.continuousAt).continuousWithinAt
  obtain ⟨s,hs,sphere⟩:=a_short_equatorial_radial_graph_meets_the_exact_unit_sphere xu un xn rp size (g ∘ v) cont form
  obtain ⟨b,smallb,eq⟩:=form s hs
  exact ⟨f (v s),ball_subset_ball (by linarith) (chart _ (inside s hs)).1,s,hs,b,smallb,eq,sphere,around s hs⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_transverse_physical_tangent_graph_near_an_equatorial_unit_point_meets_the_exact_meridian_of_that_point_on_the_exact_unit_sphere
