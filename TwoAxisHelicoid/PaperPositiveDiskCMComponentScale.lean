import TwoAxisHelicoid.PaperActualPhysicalCMDiskComponent
import TwoAxisHelicoid.PaperDyadicPhysicalPathConcatenation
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

/-- At the true physical curvature scale, an arbitrarily prescribed
normalized spatial ball inherits the intrinsic curvature bound as soon
as its fixed CM constants fit above the bounding plane. -/
theorem positive_disk_scale_cm_component
    (Z:ℂ→E3)(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))
    (m:E3)(unit:‖m‖=1)
    (cl:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1){d R H:ℝ}(dp:0<d)(rp:0<R)
    (inside:d*cmPhysicalDiskWindow 2 R < inner ℝ (Z p) m)
    (slack:cm4LemmaII21Radius 2 R+1≤H)
    (cap:∀q:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (d*H) →
      d*surfaceCurvatureScale (physicalDiskCartesian Z) q≤2):
    ∀q∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z p) (d*R)) p,
      HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (d*cm4LemmaII21Radius 2 R) ∧
      d*surfaceCurvatureScale (physicalDiskCartesian Z) q≤2:=by
  let D:=cm1OpenDisk 1
  let Q(z:ℂ):=d⁻¹ • (Z z-Z p)
  have gq(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt Q z ∧
    (inner ℝ (fderiv ℝ Q z 1) (fderiv ℝ Q z I)=0 ∧ ‖fderiv ℝ Q z 1‖=‖fderiv ℝ Q z I‖) ∧ Injective (fderiv ℝ Q z):=by
    obtain ⟨har,iso,reg⟩:=geo z hz
    have jet:HasFDerivAt Q (d⁻¹ • fderiv ℝ Z z) z:=((har.1.differentiableAt (by simp)).hasFDerivAt.sub_const (Z p)).const_smul d⁻¹
    refine ⟨(show HarmonicAt (d⁻¹ • (Z-(fun _=>Z p))) z from (har.sub (harmonicAt_const (Z p))).const_smul),?_,?_⟩
    · rw [jet.fderiv]
      simp only [smul_apply,real_inner_smul_left,real_inner_smul_right,iso.1,mul_zero,norm_smul,iso.2,and_self]
    · intro u v eq
      rw [jet.fderiv] at eq
      change d⁻¹ • (fderiv ℝ Z z u)=d⁻¹ • (fderiv ℝ Z z v) at eq
      exact reg (by simpa only [smul_inv_smul₀ dp.ne'] using congrArg (fun x:E3=>d • x) eq)
  obtain ⟨_,_,_,orig,omin,_⟩:=actual_conformal_disk_curvature_geometry Z geo
  have dil:physicalDiskCartesian Q=centeredCurvatureDilation (physicalDiskCartesian Z) p d⁻¹:=by
    funext q
    change surfaceCartesianEquiv (d⁻¹ • (Z q-Z p))=d⁻¹ • (surfaceCartesianEquiv (Z q)-surfaceCartesianEquiv (Z p))
    rw [map_smul,map_sub]
  have cur(q:D):surfaceCurvatureScale (physicalDiskCartesian Q) q=d*surfaceCurvatureScale (physicalDiskCartesian Z) q:=by
    rw [dil,centeredCurvatureDilation_curvature orig omin p q (inv_pos.mpr dp),div_inv_eq_mul,mul_comm]
  have distances(x z:D):dist (Z x) (Z z)=d*dist (Q x) (Q z):=by
    dsimp [Q];rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr dp).le,dist_sub_right,←mul_assoc,mul_inv_cancel₀ dp.ne',one_mul]
  have small(q:D):dist (Q q) (Q p)≤cmPhysicalDiskWindow 2 R ↔ dist (Z q) (Z p)≤d*cmPhysicalDiskWindow 2 R:=by
    rw [distances q p,mul_le_mul_iff_right₀ dp]
  have comp:IsCompact {q:D|dist (Q q) (Q p)≤cmPhysicalDiskWindow 2 R}:=by
    rw [show {q:D|dist (Q q) (Q p)≤cmPhysicalDiskWindow 2 R}={q:D|dist (Z q) (Z p)≤d*cmPhysicalDiskWindow 2 R} from Set.ext small]
    exact positive_closed_disk_has_compact_ball_preimage _ emb m unit cl p inside
  have eb:Topology.IsEmbedding (fun q:D=>Q q):=(Homeomorph.smulOfNeZero d⁻¹ (inv_ne_zero dp.ne')).isEmbedding.comp
    ((Homeomorph.subRight (Z p)).isEmbedding.comp emb)
  have hc:=actual_physical_cm_disk_component Q gq eb p (by norm_num:0<(2:ℝ)) rp comp (fun q path=>
    (cur q).trans_le (cap q (((path.of_dist_scale dp distances).mono (mul_le_mul_of_nonneg_left slack dp.le)))))
  have eq:(fun t:D=>Q t) ⁻¹' ball (Q p) R=(fun t:D=>Z t) ⁻¹' ball (Z p) (d*R):=by
    ext q
    change dist (Q q) (Q p)<R ↔ dist (Z q) (Z p)<d*R
    rw [distances q p,mul_lt_mul_iff_right₀ dp]
  intro q hq
  obtain ⟨path,bound⟩:=hc q (eq ▸ hq)
  exact ⟨path.of_dist_scale dp distances,(cur q).symm.trans_le bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_disk_scale_cm_component
