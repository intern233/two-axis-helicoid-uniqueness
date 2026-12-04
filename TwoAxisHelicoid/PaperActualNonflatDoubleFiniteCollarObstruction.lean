import TwoAxisHelicoid.PaperActualCurvedChartExcludesCollars
import TwoAxisHelicoid.PaperCurvedPatchUniformBounds
import TwoAxisHelicoid.PaperDoubleStableFiniteDiskCover
import TwoAxisHelicoid.PaperNonflatLeafCurvatureDense
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A nonplanar geometrically double leaf accumulating at no singular point
except o would have a marked point and a finite radial ball which cannot be
enclosed in any genuinely isothermally disk-covered neighborhood. No assumed
stability, externally prescribed curvature bound, pointwise parameter
density, or topological disk absorption is used. -/
theorem BlowdownRegularAtlas.nonflat_actual_double_excludes_one_finite_disk_cover
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (o:E3) (absent:o∉A.leaf x) (only:closure (A.leaf x) ∩ S⊆{o})
    (nf:¬∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫=0) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ u v w,k.inner u v w=(‖u.position-o‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner u v w) ∧
      DifferentialGeometry.RiemannianMetricComplete k ∧
      ∃ q:IntrinsicBlowdownLeaf A x,∃ R:ℝ,0<R ∧
      ∀ (U:Set (IntrinsicBlowdownLeaf A x)) (F:RiemannUnitDisk→IntrinsicBlowdownLeaf A x)
        (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U),
        IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)) →
        F ⟨0,mem_ball_self zero_lt_one⟩=q →
        ({w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R)}⊆U) →
        ∀ Z:ℂ→E3,(∀ z:RiemannUnitDisk,(F z).position-o=Z z) → ContDiffOn ℝ ∞ Z unitDiskOpen →
        (∀ z∈unitDiskOpen,HarmonicAt Z z) →
        (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) →
        (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) → False := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let X:=fun v:IntrinsicBlowdownLeaf A x=>v.position-o
  let g:=A.intrinsicLeafInducedMetric reg
  let Y₀:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  have away(v:IntrinsicBlowdownLeaf A x):X v≠0:=fun H=>absent ((sub_eq_zero.mp H) ▸ v.mem_leaf)
  obtain ⟨k,scaled,complete⟩:=A.single_point_accumulation_radial_complete hfiner reg o absent only regular hits outside
  obtain ⟨q,curved⟩:=(A.nonflat_regular_leaf_curved_in_every_neighborhood reg nf p).exists
  let e:=chartAt ℂ q
  obtain ⟨radius,rpos,_,src,zero,_,_⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg q)
  have e0:e q=0:=zero
  have base:e.symm 0=q:=(congrArg e.symm e0.symm).trans (e.left_inv src)
  have cen:(0:ℂ)∈e.target:=e0 ▸ e.map_source src
  have spec:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)).2
  let H:=coordinateToEuclidean ∘ (Y₀ ∘ e.symm)
  let Y:=fun z=>H z-o
  have yEq(z:ℂ):X (e.symm z)=Y z:=congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian _).symm
  have geom(z:ℂ)(hz:z∈e.target):
      (⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z):=by
    simpa only [Y,fderiv_sub_const] using (physical_geometry_of_harmonic_immersion_chart e spec hz).2
  have sy:ContDiffOn ℝ ∞ Y e.target:=by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    exact (coordinateToEuclidean.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt ((spec z hz).1 j)).contDiffAt))).sub contDiffAt_const
  obtain ⟨sm,im,rg,mn⟩:=A.intrinsicLeaf_minimal_data reg
  have gauss:=minimal_nonpos_curv_scale_sq g sm im rg mn q
  have neg:surfaceGaussianCurvature g (e.symm 0)<0:=by rw [base];nlinarith [sq_pos_of_pos curved]
  obtain ⟨r,m,b,C,rp,mp,bp,cn,sub,shape,spd,small⟩:=centered_curved_parameter_has_uniform_core g k e.open_target cen e.symm.continuousOn sy neg
    (by rw [←yEq];exact away _) (geom 0 cen).2
  obtain ⟨sx,actual⟩:=A.translated_position_induces_leaf_metric reg o
  obtain ⟨R,Rp,large,exclude⟩:=actual_curved_isothermal_patch_excludes_wide_stable_collars X sx away g k complete actual scaled rp mp bp cn
    e.symm (e.symm.continuousOn.mono sub) (e.symm.injOn.mono sub) Y (fun z _=>yEq z) (sy.mono sub)
    (fun z hz=>(geom z (sub hz)).1) (fun z hz=>(geom z (sub hz)).2) (fun z hz=>by rw [yEq];exact shape z hz) spd 1
  refine ⟨k,scaled,complete,q,R,Rp,?_⟩
  intro U F loc inside cover mark room Z eq sz harm iso regularZ
  have room':{w|riemannianEDistOf k (e.symm 0) w≤ENNReal.ofReal (2*R)}⊆U:=base ▸ room
  have into:MapsTo e.symm (ball 0 r) U:=fun z hz=>room' ((small z hz).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  exact exclude U F loc inside cover (mark.trans base.symm) into room' Z eq sz harm iso regularZ
    (A.actual_double_supplies_finite_disk_collar_stability hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o F loc Z eq harm iso regularZ)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nonflat_actual_double_excludes_one_finite_disk_cover
