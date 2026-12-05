import TwoAxisHelicoid.PaperEveryInteriorTranslatedFullTurnWindowOfOneActualFixedFrameOriginalSpiralHasTheNormalizedDominantCoordinateAndExactStereographicGaussDifferentialsOfThePhysicalStokesEstimate
import TwoAxisHelicoid.PaperTheCartesianSlopeOfAnActualShallowGraphIsLipschitzInItsStereographicNormalAndItsAngularMomentDriftHasAnAbsoluteCubicSlopeBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff ComplexConjugate

/-- The angular-moment estimate for actual original material, on any closed
retained interior band starting at a positive real horizontal projection.
No horizontal primitive or holomorphic Gauss coordinate is an input. -/
theorem on_any_interior_one_turn_band_of_a_true_original_fixed_frame_spiral_the_actual_marked_physical_cartesian_slopes_differ_by_a_uniform_multiple_of_the_two_circle_errors_the_seam_cost_and_the_cube_of_the_uniform_slope
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a R B ε:ℝ}(ap:0<a)(rp:1≤R)(bp:0≤B)(ep:0≤ε)(small:ε≤1/64)
    {m:E3}(unit:‖m‖=1)(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))
    (project:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),
      concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (F (r,t))))=r.val • orientationRay (t.val:OrientationCircle))
    (tilt:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),let n:=N (coordinateToEuclidean (s.position (F (r,t))));‖n-m‖≤2*ε ∨ ‖n+m‖≤2*ε)
    (z₀:ℂ){ρ T δ S:ℝ}(radius:0<ρ)(scale:exp z₀=(ρ:ℂ))(tp:0≤T)(dp:0≤δ)(sp:0≤S):
    let h:=originalFixedFrameLogHeight s F a m
    let Z:=physicalSpiralLogPoint
    let p:=fun z=>materialCartesianSlopeOfLogHeight h 1 (z+z₀)
    let J:=Icc (0:ℝ) T
    let K:=Icc (0:ℝ) (2*Real.pi)
    (∀x∈J,∀t∈K,Z x t+z₀∈originalFixedFrameLogDomain R B) →
    (∀t∈K,‖p (Z 0 t)-p (Z 0 0)‖≤δ ∧ ‖p (Z T t)-p (Z T 0)‖≤δ) →
    (∀x∈J,‖p (Z x (2*Real.pi))-p (Z x 0)‖≤S*Real.exp (-(3/4)*x)) →
    ‖p (Z 0 0)-p (Z T 0)‖≤6000*(S+δ+(4*ε)^3):=by
  intro h Z p J K inside circles seam
  let k:=2*Real.pi
  let e:=4*ε
  have kp:0<k:=by dsimp [k];positivity
  have kl:1≤k:=by dsimp [k];linarith [Real.pi_gt_three]
  have kh:k≤8:=by dsimp [k];linarith [Real.pi_lt_four]
  have ee:0≤e:=by dsimp [e];positivity
  have low:e≤1/16:=by dsimp [e];linarith
  have eta:(1+k)*(2*e^2)≤1/2:=by
    have er:= (sq_le_sq₀ ee (by norm_num : 0≤(1/16:ℝ))).mpr low
    have v:0≤2*e^2:=by positivity
    nlinarith only [mul_le_mul_of_nonneg_right kh v,er]
  obtain ⟨W,base,stage⟩:=a_translated_window_of_a_true_fixed_frame_original_rectangle_has_the_literal_normalized_dominant_coordinate_differential_used_by_the_gauss_stokes_estimate s normal ap rp bp ep (by linarith) unit F project tilt z₀
  let Q:=materialHorizontalLogProjection ρ
  have q(z:ℂ):exp (z+z₀)=Q z:=translating_the_actual_physical_log_projection_by_a_real_offset_and_a_whole_turn_is_exactly_the_rescaled_standard_projection scale z
  have at0:Z 0 0=0:=by rfl
  have zs (x:ℝ):Z x k=Z x 0+(2*Real.pi:ℝ) • I:=by
    apply Complex.ext <;> simp [Z,physicalSpiralLogPoint,k,Complex.real_smul]
  have same (x:ℝ)(_hx:x∈J):Q (Z x k)=Q (Z x 0):=by
    change exp (Z x k)*(ρ:ℂ)=exp (Z x 0)*(ρ:ℂ)
    rw [zs,exp_add,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]
  have zeroJ:0∈J:=⟨le_rfl,tp⟩
  have topJ:T∈J:=⟨tp,le_rfl⟩
  have zeroK:0∈K:=⟨le_rfl,kp.le⟩
  have b₀:‖p (Z 0 0)‖≤e:=(stage _ (inside 0 zeroJ 0 zeroK)).2.1
  have b₁:‖p (Z T 0)‖≤e:=(stage _ (inside T topJ 0 zeroK)).2.1
  apply the_proven_one_turn_moment_drift_implies_an_absolute_cartesian_slope_bound_by_the_two_circle_errors_and_the_cube_of_the_uniform_slope ee (by linarith) dp sp kl kh b₀ b₁
  rw [norm_sub_rev]
  apply for_a_true_graph_with_its_dominant_horizontal_primitive_the_stereographic_gauss_drift_between_marks_is_uniformly_controlled_by_end_circle_oscillations_exponentially_decaying_slope_separation_and_the_cube_of_the_slope_bound W p tp kp radius ee (by linarith) sp (p (Z 0 0)) (p (Z T 0)) b₀ b₁ eta _ _ same circles seam
  · change W (Z 0 0)=Q (Z 0 0)
    rw [at0];exact base.trans (q 0)
  · intro x hx t ht
    obtain ⟨sw,bd,df,G,ag,gg⟩:=stage _ (inside x hx t ht)
    exact ⟨sw,bd,fun v=>by simpa only [q] using df v,G,ag,gg⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_interior_one_turn_band_of_a_true_original_fixed_frame_spiral_the_actual_marked_physical_cartesian_slopes_differ_by_a_uniform_multiple_of_the_two_circle_errors_the_seam_cost_and_the_cube_of_the_uniform_slope
