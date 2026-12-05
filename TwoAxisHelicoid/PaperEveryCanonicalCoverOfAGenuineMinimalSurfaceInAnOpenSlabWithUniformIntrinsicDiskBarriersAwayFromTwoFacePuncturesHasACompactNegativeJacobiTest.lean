import TwoAxisHelicoid.PaperTheCubicTwoPoleWeightYieldsACompletePhysicalMetricOnAnyImmersedSlabSurfaceWithRegularPlaqueBarriersAwayFromOnePunctureOnEachFace
import TwoAxisHelicoid.PaperACompleteConformalCoveringDiskForAnySubharmonicAnalyticLogarithmicWeightOnAGenuineMinimalImmersionHasANegativePhysicalJacobiTest
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine covering disk in any open slab between two differently placed
face punctures has a negative Jacobi variation, provided regular physical
disk barriers exist at the other finite accumulation points of this leaf. -/
theorem every_regular_two_face_immersed_minimal_slab_leaf_with_a_genuine_harmonic_unit_disk_cover_has_a_negative_compact_physical_jacobi_test
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M][PreconnectedSpace M][SigmaCompactSpace M]
    (X:M→E3)(sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual:∀y v w,g.inner y v w=⟪mvfderiv 𝓘(ℝ,ℂ) X y v,mvfderiv 𝓘(ℝ,ℂ) X y w⟫)
    (p q n:E3)(nu:‖n‖=1)(W:ℝ)(width:W=⟪q-p,n⟫)(wp:0<W)
    (slab:∀y,⟪X y-p,n⟫∈Ioo 0 W)
    (charts:∀z∈closure (range X),z≠p→z≠q→∃η b:ℝ,0<η ∧ 0<b ∧ ∀y:M,dist (X y) z<η →
      ∃(r:ℝ)(f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
        y∈f '' ball 0 r ∧ ∀w:ℂ,dist w 0=r→b≤dist (X (f w)) (X y))
    (P:RiemannUnitDisk→M)(loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P)(cover:IsCoveringMap P)
    (Z:ℂ→E3)(agrees:∀u:RiemannUnitDisk,X (P u)=Z u)(smooth:ContDiffOn ℝ ∞ Z unitDiskOpen)
    (geo:∀z∈unitDiskOpen,HarmonicAt Z z ∧ (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧
      ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)):
    ∃u:ℂ→ℝ,ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u⊆unitDiskOpen ∧
      (∫ z,planeGradientSq u z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(u z)^2)<0:=by
  let C:=twoFaceConvexCorrection W ‖p-q‖
  let L:=3*‖p-q‖/W+C
  let G:=fun z=>twoFaceLogWeight p q n W C z-L
  obtain ⟨k,complete,form⟩:=two_face_cubic_log_weight_gives_a_complete_physical_metric_on_any_regular_immersed_slab_leaf
    X sm g actual p q n nu W width wp slab charts
  let h:=localPullMetric k P loc
  let _ : PreconnectedSpace RiemannUnitDisk:=Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  have full:=riemannian_covering_pullback_complete k complete loc cover
  have weight(z:ℂ)(hz:z∈unitDiskOpen):AnalyticAt ℝ (G ∘ Z) z ∧ 0≤(Δ (G ∘ Z)) z:=by
    have cur:=slab (P ⟨z,hz⟩)
    rw [agrees] at cur
    obtain ⟨an,sub⟩:=the_genuine_two_face_log_weight_is_analytic_and_subharmonic_on_every_physical_conformal_harmonic_disk
      (geo z hz).1 (geo z hz).2.1 (geo z hz).2.2 p q n nu W width wp cur
    refine ⟨an.sub analyticAt_const,?_⟩
    change 0≤(Δ ((twoFaceLogWeight p q n W C ∘ Z)-(fun _:ℂ=>L))) z
    rw [an.contDiffAt.laplacian_sub contDiffAt_const,laplacian_const,Pi.zero_apply,sub_zero]
    exact sub
  apply an_actual_complete_canonical_disk_for_a_subharmonic_log_weight_has_a_negative_compact_jacobi_test smooth
    (fun z hz=>(geo z hz).1) (fun z hz=>(geo z hz).2.1) (fun z hz=>(geo z hz).2.2) (G ∘ Z) weight h full
  intro y v
  have same:X ∘ P=(fun y:RiemannUnitDisk=>Z y):=funext agrees
  have der:mvfderiv 𝓘(ℝ,ℂ) X (P y) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) P y v)=fderiv ℝ Z y v:=by
    have comp:=mfderiv_comp y ((sm (P y)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    rw [same,mfderiv_restrict_open,mfderiv_eq_fderiv] at comp
    exact (congrArg (fun D:ℂ→L[ℝ]E3=>D v) comp).symm
  have nv:0<‖fderiv ℝ Z y 1‖:=norm_pos_iff.mpr (fun e=>one_ne_zero ((geo y y.property).2.2 (e.trans (map_zero _).symm)))
  have xx:=conformal_linear_inner (fderiv ℝ Z y) (geo y y.property).2.1.1 (geo y y.property).2.1.2 v v
  have val:h.inner y v v=(‖fderiv ℝ Z y 1‖*‖v‖/Real.exp (G (Z y)))^2:=by
    apply (localPullMetric_inner k P loc y v v).trans
    apply (form (P y) _ _).trans
    change ((Real.exp (G (X (P y))))^2)⁻¹*_ = _
    rw [agrees,actual,der,xx,real_inner_self_eq_norm_sq]
    ring
  rw [val,Real.sqrt_sq (by positivity)]
  change _=(Real.exp (G (Z y)-Real.log ‖fderiv ℝ Z y 1‖))⁻¹*‖v‖
  rw [Real.exp_sub (G (Z y)) (Real.log ‖fderiv ℝ Z y 1‖),Real.exp_log nv,inv_div]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_two_face_immersed_minimal_slab_leaf_with_a_genuine_harmonic_unit_disk_cover_has_a_negative_compact_physical_jacobi_test
