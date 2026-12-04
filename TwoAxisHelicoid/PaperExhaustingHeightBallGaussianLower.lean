import TwoAxisHelicoid.PaperActualHeightDiskGaussianLower

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- Negative curvature in the actual height metric is uniformly bounded
on every fixed intrinsic height ball of the anchored exhausting disks. -/
theorem exhausting_closed_disks_have_uniform_height_ball_gaussian_lower_bound
    {ι:Type*} (l:Filter ι) {T:E3→L[ℝ]ℝ} (unit:‖T‖≤1) (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p:ι→cm1OpenDisk 1) {C:Set E3} (compact:IsCompact C) (non:C.Nonempty)
    (inside:C⊆{v:E3|0<T v}) (anchors:∀ j,(Y j).X (p j)∈C) {R:ℝ} (rp:0≤R) :
    ∃ κ:ℝ,0≤κ ∧ ∀ᶠ j in l,∀ q:cm1OpenDisk 1,riemannianEDistOf (Y j).heightMetric (p j) q≤ENNReal.ofReal R →
      -κ^2≤ surfaceGaussianCurvature (Y j).heightMetric q := by
  obtain ⟨K,kc,ins,clip⟩:=exists_compact_trapping_height_metric_balls T unit compact non inside R
  obtain ⟨B,bound⟩:=kc.bddAbove_image T.continuous.continuousOn
  obtain ⟨δ,dp,late⟩:=exhausting_closed_disks_have_local_uniform_curvature l Y escaping kc ins
  let A:=2*universalStableCurvatureConstant/δ
  have ap:0≤A:=by dsimp only [A];exact div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans universalStableCurvatureConstant_ge_one)) dp.le
  let D:=max B 0*A
  have d0:0≤D:=mul_nonneg (le_max_right ..) ap
  refine ⟨D+2,by linarith,?_⟩
  filter_upwards [late] with j hj q hq
  have hit:(Y j).X q∈K:=clip (Y j).heightMetric (fun z:cm1OpenDisk 1=>(Y j).X z)
    ((euclidean_chart_restriction_smooth _ _ (Y j).smooth).of_le (by simp)) (fun z=>(Y j).positive z z.2)
    (Y j).speed (p j) (anchors j) q hq rp
  have curv:= (hj q hit).2 q (by simp [riemannianEDistOf,Manifold.riemannianEDist_self])
  have hi:T ((Y j).X q)≤ max B 0:=(bound ⟨_,hit,rfl⟩).trans (le_max_left ..)
  have lo:=((Y j).positive (q:ℂ) q.2).le
  have c0:=surfaceCurvatureScale_nonnegative (Y j).cartesian q
  have prod:T ((Y j).X q)*surfaceCurvatureScale (Y j).cartesian q≤D:=mul_le_mul hi curv c0 (le_max_right ..)
  have sq:=(sq_le_sq₀ (mul_nonneg lo c0) d0).mpr prod
  have est:=(Y j).toPhysicalStableHeightDisk.height_gaussian_lower_bound unit q
  linarith only [est,show -(D+2)^2≤ -(T ((Y j).X q)*surfaceCurvatureScale (Y j).cartesian q)^2-2 by nlinarith only [sq,d0]]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exhausting_closed_disks_have_uniform_height_ball_gaussian_lower_bound
