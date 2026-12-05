import TwoAxisHelicoid.PaperTheSignedPlanarCompanionCorrectionVanishesOverTheTrueAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem true_spatial_quarter_turn_is_perpendicular_and_has_the_exact_transverse_norm
    (m x:E3)(mu:‖m‖=1):
    inner ℝ x (originalPhysicalPlaneQuarterTurn m x)=0 ∧
    ‖originalPhysicalPlaneQuarterTurn m x‖^2=‖x‖^2-(inner ℝ x m)^2:=by
  have raw(u v:E3):surfaceCartesianEquiv u ⬝ᵥ surfaceCartesianEquiv v=inner ℝ u v:=by
    simpa only [surfaceEuclidean_toCartesian] using (disk_cartesian_inner (surfaceCartesianEquiv u) (surfaceCartesianEquiv v)).symm
  let j:=originalPhysicalPlaneQuarterTurn m x
  have J:surfaceCartesianEquiv j=surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv x:=rfl
  constructor
  · change inner ℝ x j=0
    rw [←raw,J,dot_cross_self]
  · change ‖j‖^2=_
    rw [←real_inner_self_eq_norm_sq,←raw,J,cross_dot_cross]
    simp only [raw,real_inner_self_eq_norm_sq,mu,one_mul,real_inner_comm m x,pow_two]

theorem vanishing_equatorial_signed_remainder_forces_unit_conjugate_norm_and_zero_scalar_product
    {ι:Type*}{l:Filter ι}(X Y n:ι→E3)(m:E3)(mu:‖m‖=1)(unitX:∀ᶠ i in l,‖X i‖=1)
    (height:Tendsto (fun i=>inner ℝ (X i) m) l (𝓝 0))
    (error:Tendsto (fun i=>Y i+originalPoleOrientationSign m (n i) • originalPhysicalPlaneQuarterTurn m (X i)) l (𝓝 0)):
    Tendsto (fun i=>‖Y i‖) l (𝓝 1) ∧ Tendsto (fun i=>inner ℝ (X i) (Y i)) l (𝓝 0):=by
  let A:=fun i=>originalPoleOrientationSign m (n i) • originalPhysicalPlaneQuarterTurn m (X i)
  have e:Tendsto (fun i=>Y i+A i) l (𝓝 0):=error
  have cv:Tendsto (fun i=>‖Y i+A i‖) l (𝓝 0):=by simpa only [norm_zero] using e.norm
  have sq:Tendsto (fun i=>‖originalPhysicalPlaneQuarterTurn m (X i)‖^2) l (𝓝 1):=by
    have h:=((tendsto_const_nhds (x:=(1:ℝ)) (f:=l)).sub (height.pow 2))
    simp only [zero_pow (by decide : 2≠0),sub_zero] at h
    apply h.congr'
    filter_upwards [unitX] with i hi
    rw [(true_spatial_quarter_turn_is_perpendicular_and_has_the_exact_transverse_norm m (X i) mu).2,hi,one_pow]
  have na:Tendsto (fun i=>‖-A i‖) l (𝓝 1):=by
    have sqr:=sq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using (show Tendsto (fun i=>Real.sqrt (‖originalPhysicalPlaneQuarterTurn m (X i)‖^2)) l (𝓝 (Real.sqrt 1)) from sqr) |>.congr (fun i=>by
      dsimp only [A];rw [norm_neg,norm_smul];rw [originalPoleOrientationSign];split <;> simp)
  constructor
  · apply na.congr_dist
    apply squeeze_zero (fun _=>dist_nonneg) (fun i=>?_) cv
    calc dist ‖-A i‖ ‖Y i‖≤dist (-A i) (Y i):=by rw [Real.dist_eq,dist_eq_norm];exact abs_norm_sub_norm_le _ _
         _=‖Y i+A i‖:=by rw [dist_comm,dist_eq_norm,sub_neg_eq_add]
  · apply squeeze_zero_norm' _ cv
    filter_upwards [unitX] with i hi
    calc ‖inner ℝ (X i) (Y i)‖=‖inner ℝ (X i) (Y i+A i)‖:=by
            rw [inner_add_right];dsimp only [A];rw [real_inner_smul_right,(true_spatial_quarter_turn_is_perpendicular_and_has_the_exact_transverse_norm m (X i) mu).1,mul_zero,add_zero]
         _≤‖X i‖*‖Y i+A i‖:=norm_inner_le_norm _ _
         _=‖Y i+A i‖:=by rw [hi,one_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_spatial_quarter_turn_is_perpendicular_and_has_the_exact_transverse_norm
#print axioms TwoAxisHelicoid.Paper.vanishing_equatorial_signed_remainder_forces_unit_conjugate_norm_and_zero_scalar_product
