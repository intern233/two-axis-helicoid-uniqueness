import TwoAxisHelicoid.PaperActualFiniteCollarMass
import TwoAxisHelicoid.SmallMassCurvatureEstimate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Shrinking one fixed genuine isothermal parameter about a curved point
gives all strictly positive bounds, a uniform radial speed bound, and
containment in the unit radial ball of the base point. -/
theorem centered_curved_parameter_has_uniform_core
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {U:Set ℂ} (ou:IsOpen U) (center:(0:ℂ)∈U)
    {c:ℂ→M} (cc:ContinuousOn c U) {Y:ℂ→E3} (sy:ContDiffOn ℝ ∞ Y U)
    (neg:surfaceGaussianCurvature g (c 0)<0) (away:Y 0≠0) (reg:Injective (fderiv ℝ Y 0)):
    ∃ r m b C:ℝ,0 < r ∧ 0 < m ∧ 0 < b ∧ 0≤C ∧ ball (0:ℂ) r⊆U ∧
      (∀ z∈ball (0:ℂ) r,m≤ -2*surfaceGaussianCurvature g (c z)*‖fderiv ℝ Y z 1‖^2 ∧ b≤ -surfaceGaussianCurvature g (c z)*‖Y z‖^2) ∧
      (∀ z∈ball (0:ℂ) r,∀ v:ℂ,‖fderiv ℝ Y z v‖≤C*‖Y z‖*‖v‖) ∧
      ∀ z∈ball (0:ℂ) r,riemannianEDistOf k (c 0) (c z)≤ENNReal.ofReal 1 := by
  let _ : MetricSpace M:=intrinsicSurfaceMetric k
  let A:=fun z=> -2*surfaceGaussianCurvature g (c z)*‖fderiv ℝ Y z 1‖^2
  let B:=fun z=> -surfaceGaussianCurvature g (c z)*‖Y z‖^2
  let H:=fun z=>‖fderiv ℝ Y z‖/‖Y z‖
  let C:=H 0+1
  have y0:0<‖Y 0‖:=norm_pos_iff.mpr away
  have v0:0<‖fderiv ℝ Y 0 1‖:=norm_pos_iff.mpr (fun H=>one_ne_zero (reg (H.trans (map_zero _).symm)))
  have A0:0<A 0:=mul_pos (by nlinarith only [neg]) (sq_pos_of_pos v0)
  have B0:0<B 0:=mul_pos (neg_pos.mpr neg) (sq_pos_of_pos y0)
  have hn:0≤H 0:=div_nonneg (norm_nonneg _) y0.le
  have nc:0≤C:=by dsimp [C];linarith
  have cy:=sy.continuousOn.continuousAt (ou.mem_nhds center)
  have dy:ContinuousAt (fderiv ℝ Y) 0:=(sy.continuousOn_fderiv_of_isOpen ou (by simp)).continuousAt (ou.mem_nhds center)
  have ck:ContinuousAt (surfaceGaussianCurvature g ∘ c) 0:=(surfaceGaussianCurvature_continuous g).continuousAt.comp (cc.continuousAt (ou.mem_nhds center))
  have ca:ContinuousAt A 0:=(continuousAt_const.mul ck).mul ((dy.clm_apply continuousAt_const).norm.pow 2)
  have cb:ContinuousAt B 0:=ck.neg.mul (cy.norm.pow 2)
  have ch:ContinuousAt H 0:=dy.norm.div cy.norm y0.ne'
  have nbh:∀ᶠ z in 𝓝 (0:ℂ), z∈U ∧ A 0/2<A z ∧ B 0/2<B z ∧ H z<C ∧ 0<‖Y z‖ ∧ dist (c z) (c 0)<1:=by
    filter_upwards [ou.mem_nhds center,ca.eventually (Ioi_mem_nhds (half_lt_self A0)),cb.eventually (Ioi_mem_nhds (half_lt_self B0)),
      ch.eventually (Iio_mem_nhds (show H 0<C by dsimp [C];linarith)),cy.norm.eventually (Ioi_mem_nhds y0),
      (cc.continuousAt (ou.mem_nhds center)).eventually (ball_mem_nhds (c 0) zero_lt_one)] with z u a b h n d
    exact ⟨u,a,b,h,n,d⟩
  obtain ⟨r,rp,near⟩:=Metric.mem_nhds_iff.mp nbh
  refine ⟨r,A 0/2,B 0/2,C,rp,half_pos A0,half_pos B0,nc,fun _ hz=>(near hz).1,
    fun _ hz=>⟨(near hz).2.1.le,(near hz).2.2.1.le⟩,?_,?_⟩
  · intro z hz v
    have h:=((div_lt_iff₀ (near hz).2.2.2.2.1).mp (near hz).2.2.2.1).le
    exact ((fderiv ℝ Y z).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro z hz
    change edist (c 0) (c z)≤ENNReal.ofReal 1
    rw [edist_dist,dist_comm]
    exact ENNReal.ofReal_le_ofReal (near hz).2.2.2.2.2.le

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.centered_curved_parameter_has_uniform_core
