import TwoAxisHelicoid.PaperWeightedDiskCurvaturePullback
import TwoAxisHelicoid.PaperPhysicalLogRadiusExactTilt
import TwoAxisHelicoid.PaperHalfspaceHeightMetric
import TwoAxisHelicoid.PaperTranslatedHarmonicJacobi

set_option maxHeartbeats 550000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix Laplacian InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- Exact Gaussian-curvature identity for the physical metric multiplied by exp(2b|X-o|²)/|X-o|². No smoothness of a completion at o is assumed. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_weighted_radius_gaussian_identity (o:E3) (absent:o∉A.leaf x) (b:ℝ) :
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    letI:=A.intrinsicLeaf_hausdorff regular
    let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
    let orig:=A.intrinsicLeafInducedMetric regular
    let U:=fun q:IntrinsicBlowdownLeaf A x=>b*‖q.position-o‖^2-Real.log ‖q.position-o‖
    ∀ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,k.inner q v w=Real.exp (2*U q)*orig.inner q v w) →
      ∀ q:IntrinsicBlowdownLeaf A x,
        let n:=harmonicChartNormal (A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)).position 0
        surfaceGaussianCurvature k q*Real.exp (2*U q)=
          -(surfaceCurvatureScale Y q)^2-4*b+2*(n ⬝ᵥ WithLp.ofLp (q.position-o))^2/‖q.position-o‖^4 := by
  let _:=A.intrinsicLeafTopology regular
  let _:=A.intrinsicLeafChartedSpace regular
  let _:=A.intrinsicLeaf_isManifold regular
  let _:=A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  let X:=fun p:IntrinsicBlowdownLeaf A x=>p.position-o
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let g:=A.intrinsicLeafInducedMetric regular
  obtain ⟨sx,actual⟩:=A.translated_position_induces_leaf_metric regular o
  have away (q:IntrinsicBlowdownLeaf A x):X q≠0:=fun h=>absent ((sub_eq_zero.mp h) ▸ q.mem_leaf)
  let U:=fun q:IntrinsicBlowdownLeaf A x=>b*‖X q‖^2-Real.log ‖X q‖
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ U:=by
    intro q
    have sn:ContDiffAt ℝ ∞ (fun y:E3=>‖y‖) (X q):=contDiffAt_id.norm ℝ (away q)
    have sd:ContDiffAt ℝ ∞ (fun y:E3=>b*‖y‖^2-Real.log ‖y‖) (X q):=
      (contDiffAt_const.mul (sn.pow 2)).sub (sn.log (norm_ne_zero_iff.mpr (away q)))
    exact sd.contMDiffAt.comp q (sx q)
  dsimp only
  intro k form q
  let c:=Classical.choose (A.intrinsicLeaf_chart_at regular q)
  obtain ⟨r,rp,rs,src,center,target,position_eq⟩:= Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  let P:=A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have cm:c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x):=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)
  let Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (IntrinsicBlowdownLeaf A x) ∞:=
    {toPartialEquiv:=c.symm.toPartialEquiv,open_source:=c.open_target,open_target:=c.open_source,
     contMDiffOn_toFun:=contMDiffOn_symm_of_mem_maximalAtlas cm,contMDiffOn_invFun:=contMDiffOn_of_mem_maximalAtlas cm}
  have inc:(cm1OpenDisk r:Set ℂ)⊆Φ.source:=by intro z hz;change z∈c.target; rwa [target]
  have isoData (z:ℂ) (hz:z∈cm1OpenDisk r) : HarmonicAt (X ∘ Φ) z ∧
      (⟪fderiv ℝ (X ∘ Φ) z 1,fderiv ℝ (X ∘ Φ) z I⟫=0 ∧ ‖fderiv ℝ (X ∘ Φ) z 1‖=‖fderiv ℝ (X ∘ Φ) z I‖) ∧
      Function.Injective (fderiv ℝ (X ∘ Φ) z) := by
    have target':z∈c.target:=by rw [target];exact hz
    have physical:=physical_geometry_of_harmonic_immersion_chart c (A.intrinsicLeaf_chart_geometry regular c (chart_mem_atlas ℂ q)).2 target'
    let V:=coordinateToEuclidean ∘ (Y ∘ c.symm)
    have common:(X ∘ Φ)=fun w=>V w-o:=by funext w; rfl
    rw [common]
    exact ⟨physical.1.sub (harmonicAt_const o),by simpa only [fderiv_sub_const] using physical.2⟩
  let base:cm1OpenDisk r:=⟨0,mem_ball_self rp⟩
  have orig:Φ (base:ℂ)=q:=by change c.symm 0=q;rw [←center,c.left_inv src]
  have H:=weighted_curvature_at_actual_immersed_disk X sx U sf k
    (fun y v w=>(form y v w).trans (congrArg (fun t:ℝ=>Real.exp (2*U y)*t) (actual y v w))) Φ inc
    (fun z hz=>(isoData z hz).1) (fun z hz=>(isoData z hz).2.1) (fun z hz=>(isoData z hz).2.2) base
  have Z:=weighted_curvature_at_actual_immersed_disk X sx (fun _=>(0:ℝ)) contMDiff_const g
    (fun y v w=>by simpa using actual y v w) Φ inc (fun z hz=>(isoData z hz).1)
    (fun z hz=>(isoData z hz).2.1) (fun z hz=>(isoData z hz).2.2) base
  have zero:(Δ (((fun _:IntrinsicBlowdownLeaf A x=>(0:ℝ))) ∘ Φ)) base=0:=(harmonicAt_const (c:=(0:ℝ))).2.self_of_nhds
  rw [zero] at Z
  simp only [mul_zero,Real.exp_zero,one_mul,sub_zero] at Z
  let W:=X ∘ Φ
  let E:=‖fderiv ℝ W base 1‖^2
  have ny:W base≠0:=away _
  have sp:0<E:=sq_pos_of_pos (norm_pos_iff.mpr (fun h=>one_ne_zero ((isoData base base.property).2.2 (h.trans (map_zero _).symm))))
  have hw:=(isoData base base.property).1
  have la:=actual_radius_squared_and_log_laplacian_bound hw (isoData base base.property).2.1 ny
  have sn:ContDiffAt ℝ 2 (fun w=>‖W w‖) (base:ℂ):=hw.1.norm ℝ ny
  have ss:=sn.pow 2
  have lg:=sn.log (norm_ne_zero_iff.mpr ny)
  have scale:(Δ (fun z=>b*‖W z‖^2)) base=b*(Δ (fun z=>‖W z‖^2)) base:=by
    exact laplacian_smul b ss
  have sub:(Δ (U ∘ Φ)) base=(Δ (fun z=>b*‖W z‖^2)) base-(Δ (fun z=>Real.log ‖W z‖)) base:=
    ((contDiffAt_const.mul ss).laplacian_sub lg)
  rw [scale,la.1] at sub
  obtain ⟨sm,im,rg,mn⟩:=A.intrinsicLeaf_minimal_data regular
  have scaleSq:=minimal_nonpos_curv_scale_sq g sm im rg mn q
  rw [orig] at H Z
  change surfaceGaussianCurvature k q * (Real.exp (2*U q)*E)=
    -jacobiPotentialDensity (surfaceCartesianEquiv ∘ W) base/2 - (Δ (U ∘ Φ)) base at H
  change surfaceGaussianCurvature g q * E= -jacobiPotentialDensity (surfaceCartesianEquiv ∘ W) base/2 at Z
  let Q:=surfaceCartesianEquiv ∘ W
  let n:=harmonicChartNormal P.position 0
  have germ:Q=ᶠ[𝓝 (0:ℂ)] fun z=>P.position z-surfaceCartesianEquiv o:=by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    change surfaceCartesianEquiv ((c.symm z).position-o)=_
    rw [position_eq z hz,map_sub]
    rfl
  have normal:harmonicChartNormal Q base=n:=by
    change harmonicChartNormal Q 0=_
    have same:harmonicChartNormal Q 0=harmonicChartNormal (fun z=>P.position z-surfaceCartesianEquiv o) 0:=by
      simp only [harmonicChartNormal,planePartial,germ.fderiv_eq]
    exact same.trans (congrFun (normal_and_jacobi_density_invariant_under_translation P.position (surfaceCartesianEquiv o)).1 0)
  have pt:W base=X q:=congrArg X orig
  have val:Q base=WithLp.ofLp (q.position-o):=congrArg surfaceCartesianEquiv pt
  have exactLap:=physical_log_radius_laplacian_normal_tilt hw (isoData base base.property).2.1 (isoData base base.property).2.2 ny
  change (Δ (fun w=>Real.log ‖W w‖)) base=2*E*(harmonicChartNormal Q base ⬝ᵥ Q base)^2/‖W base‖^4 at exactLap
  rw [normal,val,pt] at exactLap
  change (Δ (U ∘ Φ)) base=b*(4*E)-(Δ (fun w=>Real.log ‖W w‖)) base at sub
  change (surfaceCurvatureScale Y q)^2= -surfaceGaussianCurvature g q at scaleSq
  change surfaceGaussianCurvature k q*Real.exp (2*U q)= -(surfaceCurvatureScale Y q)^2-4*b+2*(n ⬝ᵥ WithLp.ofLp (q.position-o))^2/‖X q‖^4
  rw [scaleSq]
  apply (mul_left_inj' sp.ne').mp
  rw [mul_assoc,H,sub,exactLap,←Z]
  ring

end TwoAxisHelicoid.Paper
