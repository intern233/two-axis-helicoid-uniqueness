import TwoAxisHelicoid.PaperActualConformalDiskCurvatureGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
private local instance:PreconnectedSpace (cm1OpenDisk 1):=isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- Embeddedness and the spatial closure on the positive side make
a closed ball wholly on that side genuinely compact on the disk. -/
theorem positive_closed_disk_has_compact_ball_preimage {M:Type*}[TopologicalSpace M]
    (Z:M→E3)(emb:Topology.IsEmbedding Z)(m:E3)(unit:‖m‖=1)
    (closedSide:∀z∈closure (range Z),0 < inner ℝ z m → z∈range Z)
    (p:M){d:ℝ}(inside:d < inner ℝ (Z p) m):IsCompact {q:M|dist (Z q) (Z p)≤d}:=by
  have eq:Z '' {q:M|dist (Z q) (Z p)≤d}=closedBall (Z p) d∩closure (range Z):=by
    ext z
    constructor
    · rintro ⟨q,h,rfl⟩
      exact ⟨h,subset_closure (mem_range_self q)⟩
    · rintro ⟨b,c⟩
      have dist:‖Z p-z‖≤d:=by simpa only [←dist_eq_norm,dist_comm (Z p) z] using (mem_closedBall.mp b)
      have diff:=real_inner_le_norm (Z p-z) m
      rw [inner_sub_left,unit,mul_one] at diff
      obtain ⟨q,rfl⟩:=closedSide z c (by linarith)
      exact ⟨q,b,rfl⟩
  exact emb.isCompact_iff.mpr (eq ▸ (isCompact_closedBall _ _).inter_right isClosed_closure)

/-- Construction of a curvature-preserving finite Gauss chart at a
positive disk point, after any prescribed rotation and change of scale. -/
theorem positive_leaf_normalized_curvature_chart (Z:ℂ→E3)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))(m:E3)(unit:‖m‖=1)
    (closedSide:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1)(O:E3≃ₗᵢ[ℝ]E3){d:ℝ}(dp:0<d)(inside:d < inner ℝ (Z p) m)
    (bounded:∀q:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (d*(1/32)) → d*surfaceCurvatureScale (physicalDiskCartesian Z) q≤2):
    ∃(X:ℂ→Fin 3→ℝ)(G:ℂ→ℂ),X 0=0 ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      (∀z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧ HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z) ∧
      (∀z∈ball (0:ℂ) (1/4096),Z p+d • O.symm (coordinateToEuclidean (X z))∈range (fun q:cm1OpenDisk 1=>Z q)) ∧
      chartCurvatureScale X 0=d*surfaceCurvatureScale (physicalDiskCartesian Z) p:=by
  let D:=cm1OpenDisk 1
  let V:=O ∘ Z
  let Q(z:ℂ):=d⁻¹ • (V z-V p)
  have gv(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt V z ∧
    (inner ℝ (fderiv ℝ V z 1) (fderiv ℝ V z I)=0 ∧ ‖fderiv ℝ V z 1‖=‖fderiv ℝ V z I‖) ∧ Injective (fderiv ℝ V z):=
    rotated_physical_harmonic_conformal_immersion O (geo _ hz).1 (geo _ hz).2.1 (geo _ hz).2.2
  have gq(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt Q z ∧
    (inner ℝ (fderiv ℝ Q z 1) (fderiv ℝ Q z I)=0 ∧ ‖fderiv ℝ Q z 1‖=‖fderiv ℝ Q z I‖) ∧ Injective (fderiv ℝ Q z):=by
    obtain ⟨har,iso,reg⟩:=gv z hz
    have jet:HasFDerivAt Q (d⁻¹ • fderiv ℝ V z) z:=((har.1.differentiableAt (by simp)).hasFDerivAt.sub_const (V p)).const_smul d⁻¹
    refine ⟨(show HarmonicAt (d⁻¹ • (V-(fun _=>V p))) z from (har.sub (harmonicAt_const (V p))).const_smul),?_,?_⟩
    · rw [jet.fderiv]
      simp only [smul_apply,real_inner_smul_left,real_inner_smul_right,iso.1,mul_zero,norm_smul,iso.2,and_self]
    · intro u v eq
      rw [jet.fderiv] at eq
      change d⁻¹ • (fderiv ℝ V z u)=d⁻¹ • (fderiv ℝ V z v) at eq
      exact reg (by simpa only [smul_inv_smul₀ dp.ne'] using congrArg (fun x:E3=>d • x) eq)
  obtain ⟨g,sm,metric,reg,minimal,nonpos⟩:=actual_conformal_disk_curvature_geometry Q gq
  obtain ⟨_,_,_,orig,omin,_⟩:=actual_conformal_disk_curvature_geometry V gv
  have dil:physicalDiskCartesian Q=centeredCurvatureDilation (physicalDiskCartesian V) p d⁻¹:=by
    funext q
    change surfaceCartesianEquiv (d⁻¹ • (V q-V p))=d⁻¹ • (surfaceCartesianEquiv (V q)-surfaceCartesianEquiv (V p))
    rw [map_smul,map_sub]
  have cur(q:D):surfaceCurvatureScale (physicalDiskCartesian Q) q=d*surfaceCurvatureScale (physicalDiskCartesian Z) q:=by
    rw [dil,centeredCurvatureDilation_curvature orig omin p q (inv_pos.mpr dp),div_inv_eq_mul]
    rw [show surfaceCurvatureScale (physicalDiskCartesian V) q=surfaceCurvatureScale (physicalDiskCartesian Z) q from physical_disk_curvature_rotation Z O geo q,mul_comm]
  have physical(q:D):coordinateToEuclidean (physicalDiskCartesian Q q)=Q q:=surfaceEuclidean_toCartesian _
  have length(q:D):‖coordinateToEuclidean (physicalDiskCartesian Q q)‖≤1 ↔ dist (Z q) (Z p)≤d:=by
    rw [physical];change ‖d⁻¹ • (O (Z q)-O (Z p))‖≤1 ↔ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr dp).le,←O.map_sub,O.norm_map,←div_eq_inv_mul,div_le_iff₀ dp,one_mul,dist_eq_norm]
  have comp:IsCompact {q:D|‖coordinateToEuclidean (physicalDiskCartesian Q q)‖≤1}:=by
    have same:{q:D|‖coordinateToEuclidean (physicalDiskCartesian Q q)‖≤1}={q:D|dist (Z q) (Z p)≤d}:=Set.ext length
    rw [same];exact positive_closed_disk_has_compact_ball_preimage _ emb m unit closedSide p inside
  have distances(x z:D):dist (Z x) (Z z)=d*dist (coordinateToEuclidean (physicalDiskCartesian Q x)) (coordinateToEuclidean (physicalDiskCartesian Q z)):=by
    rw [physical,physical]
    change dist (Z x) (Z z)=d*dist (d⁻¹ • (O (Z x)-O (Z p))) (d⁻¹ • (O (Z z)-O (Z p)))
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr dp).le,dist_sub_right,O.dist_map,←mul_assoc,mul_inv_cancel₀ dp.ne',one_mul]
  have zero:physicalDiskCartesian Q p=0:=by simp [physicalDiskCartesian,Q]
  obtain ⟨f,G,at0,an,data,eq⟩:=local_compact_physical_gauss_chart g (physicalDiskCartesian Q) p sm metric reg minimal nonpos zero comp
    (fun q h=>(cur q).trans_le (bounded q (h.of_dist_scale dp distances)))
  refine ⟨(physicalDiskCartesian Q) ∘ f,G,by rw [comp_apply,at0,zero],an,data,?_,eq.trans (cur p)⟩
  intro z _
  refine ⟨f z,?_⟩
  rw [comp_apply,physical]
  change Z (f z)=Z p+d • O.symm (d⁻¹ • (O (Z (f z))-O (Z p)))
  rw [O.symm.map_smul,O.symm.map_sub,O.symm_apply_apply,O.symm_apply_apply,smul_inv_smul₀ dp.ne',add_sub_cancel]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_leaf_normalized_curvature_chart
