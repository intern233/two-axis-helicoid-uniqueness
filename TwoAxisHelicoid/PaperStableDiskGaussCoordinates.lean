import TwoAxisHelicoid.PaperExhaustingDisksUniformCurvature
import TwoAxisHelicoid.PaperFiniteGaussUniformJets
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.FiniteExponentialMetric

noncomputable section
set_option maxHeartbeats 700000
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- A true coordinate at each point, with a shared preassigned spatial
dilation. The chart differential is given by bounded holomorphic
Weierstrass data on one fixed parameter disk. -/
def HasUniformPhysicalGaussCoordinate {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T)
    (p:cm1OpenDisk 1) (a:ℝ) : Prop :=
    ∃ (F:ℂ→cm1OpenDisk 1) (G:ℂ→ℂ),F 0=p ∧
      (∀ z∈ball (0:ℂ) (1/4096),IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧
      AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      ∀ z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧
       HasFDerivAt (fun z=>a • (Y.cartesian (F z)-Y.cartesian p))
         (nullRealDerivative (finiteGaussTriple (G z) 1)) z

theorem PhysicalStableHeightDisk.uniform_gauss_coordinate_of_curvature
    {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) (p:cm1OpenDisk 1) {a R:ℝ}
    (ap:0<a) (_rp:0<R) (large:(1:ℝ)≤a*R)
    (compact:IsCompact {q|riemannianEDistOf Y.ordinaryMetric p q≤ENNReal.ofReal (2*R)})
    (bounded:∀ q:cm1OpenDisk 1,riemannianEDistOf Y.ordinaryMetric p q≤ENNReal.ofReal R →
       surfaceCurvatureScale Y.cartesian q≤2*a) : HasUniformPhysicalGaussCoordinate Y p a := by
  let g:=Y.ordinaryMetric
  let Z:cm1OpenDisk 1→Fin 3→ℝ:=fun q=>a • (Y.cartesian q-Y.cartesian p)
  let k:=scaleMetric (a^2) (sq_pos_of_pos ap) g
  have compactK:IsCompact {q|riemannianEDistOf k p q≤ENNReal.ofReal (3*(1/32))}:=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed k p (by norm_num))
      (scaled_intrinsic_surface_ball_subset g p ap (by nlinarith : 3*(1/32:ℝ)≤a*(2*R)))
  have dom (z:ℂ)(hz:z∈ball 0 (3*(1/32):ℝ)):=framed_exp_domain_of_compact_distance_ball k p compactK hz
  have smoothZ:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Z:=
    (show ContDiff ℝ ∞ (fun v:Fin 3→ℝ=>a • (v-Y.cartesian p)) from
      (contDiff_id.sub contDiff_const).const_smul a).contMDiff.comp Y.cartesian_smooth
  have regZ (x:cm1OpenDisk 1):RegularImmersionChart Z (chartAt ℂ x):=
    regular_chart_positive_dilation (Y.cartesian_regular x) ap _
  have minZ (x:cm1OpenDisk 1):coordinateMeanCurvature (Z ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0:=
    coordinate_minimal_dilation_translation ap.ne' _ (Y.cartesian_minimal x)
  have negK:=surface_nonpositive_curvature_scale g (sq_pos_of_pos ap) Y.ordinary_nonpositive
  have curvZ (z:ℂ) (hz:z∈ball (0:ℂ) (1/32)):surfaceCurvatureScale Z (framedExpMap k p z)≤2:=by
    have small:=finite_exponential_distance_le_norm k p dom (ball_subset_ball (by norm_num : (1:ℝ)/32≤3*(1/32)) hz)
    have mz:‖z‖≤1/32:=by simpa only [mem_ball_zero_iff] using (mem_ball_zero_iff.mp hz).le
    have hh:=scaled_intrinsic_surface_ball_subset g p ap (by linarith : (1:ℝ)/32≤a*R) (small.trans (ENNReal.ofReal_le_ofReal mz))
    exact (positive_surface_dilation_curvature Y.cartesian_regular Y.cartesian_minimal ap (Y.cartesian p) _).trans_le ((div_le_iff₀ ap).mpr (bounded _ hh))
  obtain ⟨Φ,G,zero,src,an,form⟩:=finite_bounded_immersed_gauss_chart k smoothZ
    (positive_surface_dilation_metric g Y.cartesian_smooth Y.cartesian_isometric ap (Y.cartesian p))
    regZ minZ p dom negK curvZ
  let F:=framedExpMap k p ∘ Φ
  have F0:F 0=p:=by
    change framedExpMap k p (Φ 0)=p
    rw [zero,framedExpMap_apply,map_zero,expMap_zero]
  have loc (z:ℂ) (hz:z∈ball (0:ℂ) (1/4096)):IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z:=by
    have Φz:=Φ.isLocalDiffeomorphAt _ _ _ (src ▸ hz)
    have ez:=(finite_exponential_metric_data k p isOpen_ball dom negK).2.2.2.2 ⟨Φ z,
      ball_subset_ball (by norm_num : (1:ℝ)/64≤3*(1/32)) (form z hz).1⟩
    exact IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=cm1OpenDisk 1) Φz ez
  exact ⟨F,G,F0,loc,an,fun z hz=> (form z hz).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalStableHeightDisk.uniform_gauss_coordinate_of_curvature
