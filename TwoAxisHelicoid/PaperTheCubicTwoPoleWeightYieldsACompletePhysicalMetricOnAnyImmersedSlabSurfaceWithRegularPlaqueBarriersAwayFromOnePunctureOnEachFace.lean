import TwoAxisHelicoid.PaperACompleteMetricFromTwoOppositeFacePolesUsingTheNonexpandingRadialCoordinatesOfEachTrueDisplacementAndGenuineLocalDiskBarriers
import TwoAxisHelicoid.PaperTheAnalyticCubicTwoPoleLogarithmicWeightOnAnActualHarmonicConformalDiskIsSubharmonicEverywhereInThePhysicalOpenSlab
import TwoAxisHelicoid.PaperHalfspaceBoundaryMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem twoFaceLogWeight_smooth_in_the_open_slab (p q n:E3)(W C:ℝ)(x:E3)(xp:x≠p)(xq:x≠q):
    ContDiffAt ℝ ∞ (twoFaceLogWeight p q n W C) x:=by
  have dP:ContDiffAt ℝ ∞ (fun y:E3=>Real.log ‖y-p‖) x:=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr xp)).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr xp))
  have dQ:ContDiffAt ℝ ∞ (fun y:E3=>Real.log ‖y-q‖) x:=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr xq)).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr xq))
  let u:=fun y:E3=>⟪y-p,n⟫/W
  have h:ContDiffAt ℝ ∞ u x:=((contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const).div_const W
  have blend:ContDiffAt ℝ ∞ (fun y=>twoFaceBlend (u y)) x:=(h.pow 2).mul (contDiffAt_const.sub (contDiffAt_const.mul h))
  exact (((contDiffAt_const.sub blend).mul dP).add (blend.mul dQ)).add (contDiffAt_const.mul (h.pow 2))

/-- This metric statement applies directly to arbitrary original immersed
surfaces and blowdown leaves, independently of any curvature blow-up construction. -/
theorem two_face_cubic_log_weight_gives_a_complete_physical_metric_on_any_regular_immersed_slab_leaf
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M][PreconnectedSpace M][SigmaCompactSpace M]
    (X:M→E3)(sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual:∀y v w,g.inner y v w=⟪mvfderiv 𝓘(ℝ,ℂ) X y v,mvfderiv 𝓘(ℝ,ℂ) X y w⟫)
    (p q n:E3)(nu:‖n‖=1)(W:ℝ)(width:W=⟪q-p,n⟫)(wp:0<W)
    (slab:∀y,⟪X y-p,n⟫∈Ioo 0 W)
    (charts:∀z∈closure (range X),z≠p→z≠q→∃η b:ℝ,0<η ∧ 0<b ∧ ∀y:M,dist (X y) z<η →
      ∃(r:ℝ)(f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
        y∈f '' ball 0 r ∧ ∀w:ℂ,dist w 0=r→b≤dist (X (f w)) (X y)):
    let C:=twoFaceConvexCorrection W ‖p-q‖
    let G:=fun z=>twoFaceLogWeight p q n W C z-(3*‖p-q‖/W+C)
    ∃k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M,DifferentialGeometry.RiemannianMetricComplete k ∧
      ∀y v w,k.inner y v w=((Real.exp (G (X y)))^2)⁻¹*g.inner y v w:=by
  intro C G
  have cp:0≤C:=by dsimp only [C,twoFaceConvexCorrection,twoFaceMixedBound];positivity
  have np(y:M):X y≠p:=by intro h;have t:=(slab y).1;rw [h,sub_self,inner_zero_left] at t;exact lt_irrefl _ t
  have nq(y:M):X y≠q:=by intro h;have t:=(slab y).2;rw [h,←width] at t;exact lt_irrefl _ t
  have smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (fun y=> -(G (X y))):=by
    intro y
    have da:=twoFaceLogWeight_smooth_in_the_open_slab p q n W C (X y) (np y) (nq y)
    exact (da.sub contDiffAt_const).neg.contMDiffAt.comp y (sm y)
  let k:=conformalMetricOfContDiff g (fun y=> -(G (X y))) smooth
  have form (y:M)(v w:TangentSpace 𝓘(ℝ,ℂ) y):k.inner y v w=((Real.exp (G (X y)))^2)⁻¹*g.inner y v w:=by
    rw [conformalMetricOfContDiff_inner]
    rw [two_mul,Real.exp_add,Real.exp_neg,sq,mul_inv]
  have missing (o:E3)(ho:o∈({p,q}:Set E3))(y:M):X y-o≠0:=by
    rcases (Set.mem_insert_iff.mp ho) with eq|eq
    · exact sub_ne_zero.mpr (eq ▸ np y)
    · exact sub_ne_zero.mpr ((Set.mem_singleton_iff.mp eq) ▸ nq y)
  have dominates (o:E3)(ho:o∈({p,q}:Set E3))(y:M):Real.exp (G (X y))≤‖X y-o‖:=by
    have h:=(twoFaceWeight_dominated_by_both_true_pole_distances p q n nu W C width wp cp (X y) (slab y)).2
    change Real.exp (twoFaceLogWeight p q n W C (X y)-(3*‖p-q‖/W+C))≤_
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    apply h.trans
    rw [mul_comm ‖X y-o‖]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases (Set.mem_insert_iff.mp ho) with eq|eq
    · rw [eq];exact min_le_left _ _
    · rw [Set.mem_singleton_iff.mp eq];exact min_le_right _ _
  refine ⟨k,complete_metric_of_two_dominated_pole_radials_and_regular_plaque_disks k p q
    (fun o _=>(sm.sub contMDiff_const).of_le (by simp)) missing ?_ isClosed_closure
    (fun y=>subset_closure (mem_range_self y)) charts,form⟩
  intro o ho y v
  have ds:mvfderiv 𝓘(ℝ,ℂ) (fun a=>X a-o) y=mvfderiv 𝓘(ℝ,ℂ) X y:=by
    change mvfderiv 𝓘(ℝ,ℂ) (X-(fun _=>o)) y=_
    rw [mvfderiv_sub ((sm y).mdifferentiableAt (by simp)) mdifferentiableAt_const,mvfderiv_const,sub_zero]
  rw [ds,form,actual,real_inner_self_eq_norm_sq,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
    Real.sqrt_sq (Real.exp_pos _).le,Real.sqrt_sq (norm_nonneg _),←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg (mvfderiv 𝓘(ℝ,ℂ) X y v)) (Real.exp_pos (G (X y))) (dominates o ho y)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.twoFaceLogWeight_smooth_in_the_open_slab
#print axioms TwoAxisHelicoid.Paper.two_face_cubic_log_weight_gives_a_complete_physical_metric_on_any_regular_immersed_slab_leaf
