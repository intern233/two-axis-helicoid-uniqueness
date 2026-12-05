import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasAnExactUnitCurvatureMarkOnAnExpandingTrueNormalExponentialDiskEntirelyBelowAVanishingNormalizedCeilingWithEscapingPositiveCurvatureAndIntrinsicallyConcentricStrongMacroscopicSpirals
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The finite, unscaled consequence is in the intrinsic units of the
actual original surface. All disk radii and height errors are arbitrary. -/
theorem every_genuine_first_merger_forces_remote_true_normal_disks_of_any_prescribed_radius_in_center_curvature_units_with_arbitrarily_small_positive_height_on_the_entire_disk_in_the_same_units
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=coordinateToEuclidean ∘ s.position
    let κ:=surfaceCurvatureScale s.position
    ∃n:E3,(n=m ∨ n= -m) ∧ ‖n‖=1 ∧ ∀R>0,∀ε>0,∀B:ℝ,∃p:s.carrier,
      B<‖X p‖ ∧ 0<κ p ∧ IsNormalIntrinsicBall s.physicalInducedMetric p (R/κ p) ∧
      ∀u:s.carrier,riemannianEDistOf s.physicalInducedMetric p u<ENNReal.ofReal (R/κ p)→κ p*inner ℝ (X u-X p) n<ε := by
  intro X κ
  obtain ⟨n,sg,cn,w,_,_,wu,p,_,_,_,_,_,pw,pc,_,_,_,_,_,_,⟨G,_,gg,_,disks⟩,_⟩:=every_genuine_first_merger_has_an_exact_unit_curvature_mark_on_an_expanding_normal_exponential_disk_with_vanishing_normalized_ceiling_and_intrinsically_concentric_strong_macroscopic_spirals D flat normal
  refine ⟨n,sg,cn.1,?_⟩
  intro R rp ε ep B
  let c:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u) (p i)
  have az:=D.marks.shrinks.mono_left D.finer
  have sz:Tendsto (fun i=>a i*B) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using az.mul_const B
  have sep:1/2<‖w‖:=by rw [wu];norm_num
  have gs:Tendsto (fun i=>(G i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp gg
  obtain ⟨i,⟨disk,_,ceil⟩,⟨large,small,mark,far,ci⟩⟩:=(disks.and ((gg.eventually_ge_atTop R).and ((gs.eventually_lt_const ep).and ((pw.norm.eventually_const_lt sep).and ((sz.eventually_lt_const (by norm_num:0<(1/2:ℝ))).and (pc.eventually_gt_atTop 0)))))).exists
  have ap:=D.marks.positive i
  have orig:c i=κ (p i)/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 (p i)
  have mult:κ (p i)=c i*a i:=((eq_div_iff ap.ne').mp orig).symm
  have kp:0<κ (p i):=mult ▸ mul_pos ci ap
  have compare:R/κ (p i)≤(G i/c i)/a i:=by rw [mult,div_div];exact div_le_div_of_nonneg_right large (mul_pos ci ap).le
  have remote:B<‖X (p i)‖:=by
    change 1/2<‖a i • X (p i)‖ at mark
    rw [norm_smul,Real.norm_of_nonneg ap.le] at mark
    exact (mul_lt_mul_iff_right₀ ap).mp (far.trans mark)
  refine ⟨p i,remote,kp,disk.mono compare,?_⟩
  intro u dist
  have value:=ceil u (dist.trans_le (ENNReal.ofReal_le_ofReal compare))
  change inner ℝ (c i • (a i • X u-a i • X (p i))) n<(G i)⁻¹ at value
  rw [←smul_sub,real_inner_smul_left,real_inner_smul_left,←mul_assoc,←mult] at value
  exact value.trans small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_first_merger_forces_remote_true_normal_disks_of_any_prescribed_radius_in_center_curvature_units_with_arbitrarily_small_positive_height_on_the_entire_disk_in_the_same_units
