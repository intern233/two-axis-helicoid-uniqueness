import TwoAxisHelicoid.PaperEveryPointOfAConfinedOriginalArcWithLargeIntrinsicReachHasAControlledCurvatureCoreAtItsOwnSpatialWidthAndAllSheetsInThatCoresCurvatureBallHaveShortPaths
import TwoAxisHelicoid.PaperPackingControlledOriginalCurvatureCoresInASingleSpatialBallWithIncreasingIntrinsicRadialLabelsForcesCurvatureMuchLargerThanTheReciprocalBallWidth
set_option maxHeartbeats 500000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- For any requested product, a fixed multiple of the actual confinement
width suffices for the intrinsic radial subinterval. The displacement
constant and the far-field threshold are independent of that product. -/
theorem each_long_intrinsic_radial_subinterval_of_a_confined_original_arc_has_a_core_with_arbitrarily_large_width_times_curvature:
    ∃A>0,∀s:PaperSurface,∃B>0,∀H>0,∃L>0,∀{a e R:ℝ},0<a→0<e→∀{p z:s.carrier}(γ:Path p z)(w:E3),
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
    let d:=fun x q:s.carrier=>a*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    (∀t:unitInterval,X (γ t)∈ball w e)→A*e≤d p z→a*B+A*e≤‖w‖→
    (∀b∈Icc (0:ℝ) R,∃t:unitInterval,d p (γ t)=b)→∀b≥0,b+L*e≤R→
    ∃(t:unitInterval)(q:s.carrier),d p (γ t)∈Icc b (b+L*e) ∧ HasShortPhysicalPath X (γ t) q (A*e) ∧
      |d p q-d p (γ t)|≤A*e ∧ dist (X q) w≤A*e ∧ H<e*κ q ∧
      (∀v:s.carrier,dist (X v) (X q)<(κ q)⁻¹→HasShortPhysicalPath X q v (A*e) ∧ κ v≤2*κ q) := by
  obtain ⟨A,Ap,all⟩:=all_points_of_a_confined_original_arc_have_controlled_curvature_cores_on_its_width_scale_with_all_sheet_short_path_capture
  refine ⟨A,Ap,?_⟩
  intro s
  obtain ⟨B,bp,build⟩:=all s
  refine ⟨B,bp,?_⟩
  intro H hp
  obtain ⟨N,pack⟩:=packed_curvature_cores_with_separated_material_labels_and_all_sheet_capture_cannot_all_have_bounded_width_times_curvature Ap hp
  let L:=((N:ℝ)+1)*(4*A+1)
  have block:0<4*A+1:=by linarith
  have lp:0<L:=mul_pos (by positivity) block
  refine ⟨L,lp,?_⟩
  intro a e R ap ep p z γ w X κ d spatial reach remote cross b bp' fits
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have sd(x q:s.carrier):d x q=a*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have budget{x q:s.carrier}(path:HasShortPhysicalPath X x q (A*e)):|d p x-d p q|≤A*e:=by
    have near:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ap path
    change riemannianEDistOf g x q≤ENNReal.ofReal (A*e/a) at near
    rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg Ap.le ep.le) ap.le),le_div_iff₀ ap] at near
    rw [sd,sd,←mul_sub,abs_mul,abs_of_pos ap]
    have tri:|dist p x-dist p q|≤dist x q:=by simpa only [dist_comm p] using abs_dist_sub_le x q p
    exact (mul_le_mul_of_nonneg_left tri ap.le).trans (by simpa only [mul_comm a] using near)
  let v:=fun j:Fin (N+1)=>b+(j.val:ℝ)*((4*A+1)*e)
  have interval(j:Fin (N+1)):v j∈Icc b (b+L*e):=by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg block.le ep.le)),?_⟩
    have lo:(j.val:ℝ)≤(N:ℝ)+1:=by exact_mod_cast j.isLt.le
    dsimp only [v,L]
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right lo (mul_nonneg block.le ep.le)) b
  have times(j:Fin (N+1)):∃t:unitInterval,d p (γ t)=v j:=cross (v j) ⟨bp'.trans (interval j).1,(interval j).2.trans fits⟩
  choose T times using times
  have cores(j:Fin (N+1)):=build ap ep γ w spatial reach remote (T j)
  choose F moves loc high capture using cores
  have pos(j:Fin (N+1)):0<κ (F j):=by
    have jh:1≤(A*e)*κ (F j):=high j
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one jh) (mul_nonneg Ap.le ep.le)
  obtain ⟨j,large⟩:=pack X κ (d p) w ep b F loc pos (fun j=>by
    rw [←show d p (γ (T j))=b+(j.val:ℝ)*((4*A+1)*e) from times j,abs_sub_comm]
    exact budget (moves j)) (fun j k near=>budget ((capture j (F k) near).1))
  exact ⟨T j,F j,(times j) ▸ interval j,moves j,(abs_sub_comm _ _).trans_le (budget (moves j)),loc j,large,capture j⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_long_intrinsic_radial_subinterval_of_a_confined_original_arc_has_a_core_with_arbitrarily_large_width_times_curvature
