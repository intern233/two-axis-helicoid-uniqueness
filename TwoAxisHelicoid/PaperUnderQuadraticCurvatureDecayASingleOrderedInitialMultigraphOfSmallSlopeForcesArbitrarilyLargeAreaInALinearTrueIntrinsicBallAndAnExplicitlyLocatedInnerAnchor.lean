import TwoAxisHelicoid.PaperAnInitialSmallSlopeOrderedGraphBeyondThePhysicalCurvatureCoreOnAnyOriginalSurfaceForcesAnArbitrarilyLongMaterialLogarithmicTrapezoid
import TwoAxisHelicoid.PaperEverySufficientlyLongActualOrderedMaterialTrapezoidOnTheOriginalSurfaceHasArbitrarilyLargeRadiusSquaredLogarithmicAreaInOneIntrinsicBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
/-- A single ordered initial finite-turn graph gives large true intrinsic ball area after continuation. The outer-to-inner radius ratio and the ambient location of the anchor are explicit. -/
theorem quadratic_curvature_decay_and_one_small_slope_initial_ordered_multigraph_force_large_true_intrinsic_ball_area_with_a_physically_located_anchor
    (S : PaperSurface) {C A : ℝ} (c1 : 1≤C) (a0 : 0≤A)
    (decay : ∀q:S.carrier,A≤‖coordinateToEuclidean (S.position q)‖ →
      ‖coordinateToEuclidean (S.position q)‖*surfaceCurvatureScale S.position q≤C)
    {K : ℝ} (kp : 0<K) : ∃ ε : ℝ,0<ε ∧ ∀ᶠ L:ℝ in atTop,∀ (x₀ : ℝ) {y : S.carrier} {N : ℕ} (_hN : 2*utsGrowthSheets+24≤(N:ℝ))
    {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {ψ : ℂ→S.carrier} {u : ℂ→ℝ},
    let r := Real.exp x₀
    let R := Real.exp (x₀+L)
    let Ω := almostFlatLogRegion (r/400) (2048*R) (-(2*Real.pi*(N:ℝ))) N
    ∀ (_orth : ∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph : ∀z∈Ω,E (S.position (ψ z)-S.position y)=logarithmicGraph u z)
    (_smooth : SublinearSepMinimalGraph u Ω) (_slope : ∀z∈Ω,‖utsMgSlope u z‖≤ε)
    (_height : ∀z∈Ω,|u z|≤3*(r/100)+ε*Real.exp z.re)
    (_ordered : ∀z∈Ω,z+logarithmicGraphStep∈Ω→sublinearSepSeparation u z<0)
    (_clear : 2*(A+‖coordinateToEuclidean (S.position y)‖)≤r ∨ A+3*R≤‖coordinateToEuclidean (S.position y)‖),
    let anchor := ψ ⟨x₀,-Real.pi⟩
    dist (coordinateToEuclidean (S.position anchor)) (coordinateToEuclidean (S.position y)) ≤ 2*r ∧
    ENNReal.ofReal (K*R^2*L) ≤ S.physicalRiemannianArea {q | riemannianEDistOf S.physicalInducedMetric anchor q<ENNReal.ofReal ((4*Real.exp 1+2)*R)} := by
  obtain ⟨M,m1,long⟩ := arbitrarily_wide_ordered_logarithmic_trapezoids_force_arbitrarily_large_area_in_a_linear_intrinsic_ball_about_the_inner_material_anchor kp
  obtain ⟨Cb,cb,forallM⟩ := one_sufficiently_flat_ordered_multigraph_on_an_end_with_quadratic_curvature_decay_extends_across_every_material_logarithmic_trapezoid S c1 a0 decay
  obtain ⟨ε₀,e0,ext⟩ := forallM m1
  let ε := min ε₀ (1/1000)
  have ep : 0<ε := lt_min e0 (by norm_num)
  refine ⟨ε,ep,?_⟩
  filter_upwards [long,eventually_gt_atTop (0:ℝ)] with L area lp
  intro x₀ y N hn E ψ u r R Ω orth graph gm slope height ordered clear anchor
  have rp := Real.exp_pos x₀
  have Rp := Real.exp_pos (x₀+L)
  have n4 : (4:ℝ)≤N := by linarith only [hn,utsGrowthSheets_gt_ten]
  have cbp := zero_lt_one.trans_le cb
  let δ := 1/(32000*Cb)
  have dp : 0<δ := by dsimp only [δ];positivity
  obtain ⟨k,measure⟩ := area x₀ dp n4
  have h1 : r/100/4=r/400 := by ring
  have h2 : 32768*R/(2*8)=2048*R := by ring
  have Ωeq : almostFlatLogRegion (r/100/4) (32768*R/(2*8)) (-(2*Real.pi*(N:ℝ))) N=Ω := by rw [h1,h2]
  have xlo : Real.log (100*(r/100))≤x₀ := by rw [show 100*(r/100)=r by ring,show Real.log r=x₀ from Real.log_exp _]
  have xhi : x₀+L ≤ Real.log (4*R/4) := by rw [show 4*R/4=R by ring,show Real.log R=x₀+L from Real.log_exp _]
  obtain ⟨φ,v,gr,mv,ord,agree⟩ := ext (y:=y) (s:=r/100) (R_loc:=32768*R) (t:=4*R) (C₂:=8) hn (by positivity) (min_le_left ε₀ _) (by norm_num) (by positivity) (by nlinarith only [Rp]) orth (Ωeq.symm ▸ graph) (Ωeq.symm ▸ gm) (Ωeq.symm ▸ slope) (Ωeq.symm ▸ height) (Ωeq.symm ▸ ordered) xlo (by linarith only [lp] : x₀<x₀+L) xhi clear k
  let z : ℂ := ⟨x₀,-Real.pi⟩
  have pi0 := Real.pi_pos
  have mem : z∈Ω := by
    refine ⟨?_,?_,?_,?_⟩
    · exact (Real.log_lt_log (by positivity) (by change r/400<r;linarith only [rp])).trans_eq (Real.log_exp x₀)
    · have rR : r ≤ R := Real.exp_le_exp.mpr (by linarith only [lp])
      exact (show x₀=Real.log r from (Real.log_exp _).symm).trans_lt (Real.log_lt_log rp (by nlinarith only [rR,Rp]))
    · change -(2*Real.pi*(N:ℝ))< -Real.pi;nlinarith only [mul_le_mul_of_nonneg_right n4 pi0.le,pi0]
    · change -Real.pi< -(2*Real.pi*(N:ℝ))+2*Real.pi*(N:ℝ);linarith only [pi0]
  have zU : z∈pstarSCU x₀ (x₀+L) (pstarSCSlope M) δ N k := by
    simp only [pstarSCU,mem_iUnion,exists_prop]
    refine ⟨z,⟨le_rfl,by change x₀≤x₀+L;linarith only [lp],?_,?_,?_⟩,mem_ball_self dp⟩
    · change -(2*Real.pi*N-2)≤ -Real.pi;nlinarith only [mul_le_mul_of_nonneg_right n4 pi0.le,Real.pi_gt_three]
    · change -Real.pi≤ -Real.pi+k*(δ/4);linarith only [mul_nonneg (Nat.cast_nonneg k) (div_nonneg dp.le (by norm_num : (0:ℝ)≤4))]
    · change -Real.pi≤pstarSCSlope M*(x₀-x₀);rw [sub_self,mul_zero];exact neg_nonpos.mpr pi0.le
  have equal : φ z=anchor := (agree z zU (Ωeq.symm ▸ mem)).1
  have vol := measure orth gr mv ord
  change ENNReal.ofReal (K*R^2*L)≤S.physicalRiemannianArea {q|riemannianEDistOf S.physicalInducedMetric (φ z) q<ENNReal.ofReal ((4*Real.exp 1+2)*R)} at vol
  rw [equal] at vol
  refine ⟨?_,vol⟩
  have sq := pstar_sc_norm_lg orth (graph z mem)
  have ht : |u z|≤r := by nlinarith only [height z mem,mul_le_mul_of_nonneg_right (min_le_right ε₀ (1/1000)) rp.le,rp]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  change dist (coordinateToEuclidean (S.position (ψ z))) (coordinateToEuclidean (S.position y))^2 ≤ (2*r)^2
  change dist (coordinateToEuclidean (S.position (ψ z))) (coordinateToEuclidean (S.position y))^2 = r^2+(u z)^2 at sq
  nlinarith only [sq,pow_le_pow_left₀ (abs_nonneg _) ht 2,sq_abs (u z),sq_nonneg r]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_and_one_small_slope_initial_ordered_multigraph_force_large_true_intrinsic_ball_area_with_a_physically_located_anchor
