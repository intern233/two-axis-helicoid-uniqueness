import TwoAxisHelicoid.PaperLiftedChartRadialDistance
import TwoAxisHelicoid.PaperPhysicalParameterJacobiInvariant
import TwoAxisHelicoid.PaperPhysicalChartTransition
import TwoAxisHelicoid.PaperUnivalentLiftOrientation
import TwoAxisHelicoid.PaperPointedDiskChartLift
import TwoAxisHelicoid.PaperCurvedCollarContradiction
import TwoAxisHelicoid.PaperLocalPhysicalCollarMass

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Matrix Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A single radius, depending only on the quantitative physical chart
bounds, obstructs every stable conformal disk collar of that radial width.
The ambient surface may be incomplete. Only the marked radial ball must
be compact. The obstruction radius is uniform across surfaces and scales. -/
theorem uniform_curved_chart_excludes_local_radial_collars
    {r m b C:ℝ} (rp:0 < r) (mp:0 < m) (bp:0 < b) (cn:0≤C)
    (requested:ℝ) :
    ∃ R:ℝ,0<R ∧ requested<R ∧ ∀
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    (X:M→E3) (_sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (_away:∀ p,X p≠0)
    (g k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (_actual:∀ p v w,g.inner p v w=inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (_scaled:∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w)
    (c:ℂ→M) (_cc:ContinuousOn c (ball 0 r)) (_ic:InjOn c (ball 0 r))
    (Y:ℂ→E3) (_chart:∀ z∈ball (0:ℂ) r,X (c z)=Y z)
    (_sy:ContDiffOn ℝ ∞ Y (ball 0 r))
    (_iy:∀ z∈ball (0:ℂ) r,⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖)
    (_ry:∀ z∈ball (0:ℂ) r,Injective (fderiv ℝ Y z))
    (_shape:∀ z∈ball (0:ℂ) r,m≤ -2*surfaceGaussianCurvature g (c z)*‖fderiv ℝ Y z 1‖^2 ∧
      b≤ -surfaceGaussianCurvature g (c z)*‖X (c z)‖^2)
    (_speedBound:∀ z∈ball (0:ℂ) r,∀ v:ℂ,‖fderiv ℝ Y z v‖≤C*‖Y z‖*‖v‖), ∀ (U:Set M) (F:RiemannUnitDisk→M)
      (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ q,F q∈U),
      IsCoveringMap (fun q:RiemannUnitDisk=>(⟨F q,inside q⟩:U)) →
      F ⟨0,mem_ball_self zero_lt_one⟩=c 0 → MapsTo c (ball 0 r) U →
      IsCompact {q|riemannianEDistOf k (c 0) q≤ENNReal.ofReal (2*R)} →
      ({q|riemannianEDistOf k (c 0) q≤ENNReal.ofReal (2*R)}⊆U) →
      ∀ Z:ℂ→E3,(∀ q:RiemannUnitDisk,X (F q)=Z q) → ContDiffOn ℝ ∞ Z unitDiskOpen →
      (∀ z∈unitDiskOpen,HarmonicAt Z z) →
      (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) →
      (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) →
      (∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆unitDiskOpen→
        0≤∫ z,planeGradientSq v z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(v z)^2) → False := by
  obtain ⟨R,rpos,wide,exclude⟩:=no_wide_stable_collar_at_positive_density rp mp bp (max requested (C*r))
  refine ⟨R,rpos,(le_max_left _ _).trans_lt wide,?_⟩
  intro M _ _ _ _ _ _ X sX away g k actual scaled c cc ic Y chart sy iy ry shape speedBound U F loc inside cover center image compact room Z eq sz harm iso reg stable
  obtain ⟨D,distval,mass⟩:=local_compact_collar_radial_disk_mass X sX away g k actual scaled rpos F loc inside cover (by rw [center];exact compact) (by rw [center];exact room) Z eq sz harm iso reg stable
  obtain ⟨f,cf,one,base,maps,lift⟩:=pointed_chart_lifts_to_covering_disk rp inside cover cc ic image center
  have yeq(z:ℂ)(hz:z∈ball (0:ℂ) r):Z (f z)=Y z:=by
    let q:RiemannUnitDisk:=⟨f z,maps z hz⟩
    exact (eq q).symm.trans ((congrArg X (lift z hz q rfl)).trans (chart z hz))
  obtain ⟨sf,facts⟩:=physical_isothermal_transition_geometry isOpen_ball unitDiskOpen.isOpen sy sz iy iso ry reg cf (fun _ h=>maps _ h) yeq
  obtain ⟨T,hol,inj,fzero,paired⟩:=oriented_univalent_parameter_of_conformal_disk_lift rp sf (fun z hz=>(facts z hz).1) one base
  let J:=jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z)
  let h:=fun z:ℂ=>‖Z z‖/‖fderiv ℝ Z z 1‖
  let W:=fun z:ℂ=>h z^2*((1/2)*J z)
  have zn(z:ℂ)(hz:z∈unitDiskOpen):Z z≠0:=by rw [←eq ⟨z,hz⟩];exact away _
  have cj:ContinuousOn J unitDiskOpen:=(harmonic_disk_radial_potentials_continuous sz harm iso reg zn).1
  have ch:ContinuousOn h unitDiskOpen:=fun _ hz=>(harmonic_disk_reciprocal_density_analytic unitDiskOpen.isOpen harm iso reg zn hz).1.continuousAt.continuousWithinAt
  have jn(z:ℂ):0≤J z:=by
    have dot(v:Fin 3→ℝ):0≤v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
    exact add_nonneg (dot _) (dot _)
  obtain ⟨_,coef⟩:=covering_disk_physical_metric_identities X sX g k actual scaled F loc Z eq sz reg iso
  have near:=lifted_parameter_chart_radial_distance_bound (localPullMetric k F loc) rp cn sf (fun _ h=>maps _ h) base yeq
    (fun w hw=>by rw [←chart w hw];exact away _) coef (fun w hw=>(facts w hw).2) speedBound
  apply exclude T J W D hol inj fzero (fun z hz=>by obtain ⟨w,hw,e,_⟩:=paired z hz;rw [e];exact maps w hw)
    cj (fun z _=>jn z) ((ch.pow 2).mul (continuousOn_const.mul cj)) _ stable mass
  intro z hz
  obtain ⟨w,hw,et,dt⟩:=paired z hz
  let q:RiemannUnitDisk:=⟨f w,maps w hw⟩
  have eqp:F q=c w:=lift w hw q rfl
  obtain ⟨jac,weighted⟩:=physical_parameter_weighted_jacobi_identity unitDiskOpen X sX g actual F loc Z eq sz harm iso reg q
  rw [eqp] at jac weighted
  have geom:‖fderiv ℝ Z (f w) 1‖*‖fderiv ℝ f w 1‖=‖fderiv ℝ Y w 1‖:=(facts w hw).2 1
  rw [et,dt]
  refine ⟨(shape w hw).1.trans_eq ?_,(shape w hw).2.trans_eq weighted.symm,?_⟩
  · change -2*surfaceGaussianCurvature g (c w)*‖fderiv ℝ Y w 1‖^2=J q*‖fderiv ℝ f w 1‖^2
    change -2*surfaceGaussianCurvature g (c w)*‖fderiv ℝ Y w 1‖^2=jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) q*‖fderiv ℝ f w 1‖^2
    rw [jac,←geom]
    change _= -2*surfaceGaussianCurvature g (c w)*‖fderiv ℝ Z (f w) 1‖^2*‖fderiv ℝ f w 1‖^2
    ring
  · exact (distval q).le.trans ((near w hw).trans (le_max_right _ _))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_curved_chart_excludes_local_radial_collars
