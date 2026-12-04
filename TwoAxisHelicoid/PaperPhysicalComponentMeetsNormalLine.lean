import TwoAxisHelicoid.PaperTangentDiskBoundsPhysicalComponent
import TwoAxisHelicoid.SheetGraphOverPlane
import TwoAxisHelicoid.NongraphProjectionCriticalPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

/-- A true graph through a point within ρ of x meets the fixed normal line of x.
The matching point is in the same component inside the ambient ball of radius 4ρ. -/
theorem tangent_graph_component_meets_fixed_normal_line {s:PaperSurface} {a:ℝ} (ap:0<a)
    {N:s.carrier→E3} {p:s.carrier} {B D ρ:ℝ} (G:UniformTangentGraph (fun q=>a • s.position q) N p B D)
    (uN:‖N p‖=1) (Bp:0≤B) (small:4*B*D≤1/4) {n:E3} (un:‖n‖=1)
    (angle:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ‖n-σ • N p‖≤1/4)
    (perp:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (ep:0<ρ) (room:2*ρ<D/2) {x:E3} (pc:dist (a • coordinateToEuclidean (s.position p)) x<ρ):
    let Z:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    ∃q∈connectedComponentIn (Z ⁻¹' ball x (4*ρ)) p,∃t:ℝ,|t|<3*ρ ∧ Z q=x+t • n:=by
  intro Z
  let Y:=fun q=>a • s.position q
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) ap 0
  have orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0:=by
    intro q v
    have eq:fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=a • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=
      (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv
    rw [eq,smul_apply,map_smul,real_inner_smul_left,perp,mul_zero]
  obtain ⟨σ,sign,ang⟩:=angle
  obtain ⟨f,z0,d⟩:=uniformTangentGraph_section_over_plane G uN emb.isEmbedding reg orth Bp un sign ang small ep room
  let K:=normalReferencePlane n
  let U:=ball (0:K) ρ
  let c:=G.complexParameter uN ∘ f
  let h:=G.complexPosition uN ∘ f
  have eq(v:K):h v=Z (c v):=map_smul _ a _
  have zero:0∈U:=mem_ball_self ep
  have cp:c 0=p:=by dsimp [c];rw [z0,G.complexParameter_zero]
  have hz:h 0=Z p:=(eq 0).trans (congrArg Z cp)
  obtain ⟨e,he,src⟩:=actual_single_tangent_graph_is_partial_diffeomorphism ap G uN
  have cc:ContinuousOn c U:=by
    change ContinuousOn (G.complexParameter uN ∘ f) U
    rw [←he]
    apply e.contMDiffOn_toFun.continuousOn.comp (fun v hv=>(d v hv).2.2.1.continuousAt.continuousWithinAt)
    intro v hv
    rw [src];exact ball_subset_ball (by linarith) (d v hv).1
  have bd(v:K)(hv:v∈U):dist (Z (c v)) x<3*ρ:=by
    have op(w:K)(hw:w∈U):‖fderiv ℝ h w‖≤2:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ((d w hw).2.2.2.2)
    have le:‖h v-h 0‖≤2*‖v-0‖:=(convex_ball (0:K) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(d w hw).2.2.2.1.differentiableAt (by simp)) op zero hv
    rw [sub_zero,eq,hz,←dist_eq_norm] at le
    have tri:=dist_triangle (Z (c v)) (Z p) x
    have vn:=mem_ball_zero_iff.mp hv
    change dist (Z p) x<ρ at pc
    linarith
  have source:c '' U⊆Z ⁻¹' ball x (4*ρ):=by
    rintro _ ⟨v,hv,rfl⟩;exact mem_ball.mpr (lt_trans (bd v hv) (by linarith))
  have inside:c '' U⊆connectedComponentIn (Z ⁻¹' ball x (4*ρ)) p:=
    ((convex_ball (0:K) ρ).isPreconnected.image c cc).subset_connectedComponentIn ⟨0,zero,cp⟩ source
  let v:=K.orthogonalProjectionOnto (x-Z p)
  have hv:v∈U:=by
    apply mem_ball_zero_iff.mpr
    have le:=K.norm_orthogonalProjectionOnto_apply_le (x-Z p)
    exact le.trans_lt (by simpa only [←dist_eq_norm,dist_comm x (Z p)] using pc)
  let q:=c v
  have pr:K.orthogonalProjectionOnto (Z q-Z p)=v:=by
    have got:=(d v hv).2.1
    change K.orthogonalProjectionOnto (h v-G.complexPosition uN 0)=v at got
    rw [eq,G.complexPosition_zero] at got
    simpa only [Y,map_smul] using got
  have diff:K.orthogonalProjectionOnto (Z q-x)=0:=by
    have eqr:Z q-x=(Z q-Z p)-(x-Z p):=by abel
    rw [eqr,map_sub,pr,show K.orthogonalProjectionOnto (x-Z p)=v from rfl,sub_self]
  let t:=inner ℝ (Z q-x) n
  have line:Z q-x=t • n:=by
    have k:=congrArg (fun w:K=>(w:E3)) diff
    change ((normalReferencePlane n).orthogonalProjectionOnto (Z q-x):E3)=0 at k
    simpa only [normalReferencePlane_projection un,fixedNormalProjection_apply,projectedTangentVelocity,sub_eq_zero] using k
  have norm:|t|=dist (Z q) x:=by rw [dist_eq_norm,line,norm_smul,Real.norm_eq_abs,un,mul_one]
  exact ⟨q,inside ⟨v,hv,rfl⟩,t,norm ▸ bd v hv,by rw [←line];abel⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.tangent_graph_component_meets_fixed_normal_line
