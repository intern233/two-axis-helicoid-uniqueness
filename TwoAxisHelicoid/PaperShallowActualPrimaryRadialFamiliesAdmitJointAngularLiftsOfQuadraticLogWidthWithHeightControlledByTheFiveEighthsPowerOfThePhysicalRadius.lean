import TwoAxisHelicoid.PaperAtAFixedExteriorRadiusTheTrueLeafCanBeContinuedThroughQuadraticallyManyLogarithmicTurnsWithOnlyExponentiallyManyInTheLinearLogRadiusAsHeightCost
import TwoAxisHelicoid.PaperTheExponentiallyCostedGrowingDiskContinuationOnLinearRadialTailsGivesQuadraticAngularWidthAndHeightBelowTheTwoThirdsPower
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{R ε:ℝ},B<R → ε∈Ioo (0:ℝ) d → ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],
      ∀p:C(T,E3),∀u θ:C(T,ℝ),(∀t,p t∈D.atlas.leaf x ∧ L*N≤u t ∧ |θ t|≤(N:ℝ)^2/5 ∧
        ‖P (p t)‖=R*Real.exp (u t) ∧ h (p t)∈Ioc (0:ℝ) (ε*R*Real.exp (u t/2))) →
      ∃F:C(T,E3),(∀t,θ t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp ((θ t:ℂ)*I)*P (p t) ∧
        h (F t)∈Ioc (0:ℝ) (ε*R*Real.exp (5*u t/8)):=by
  intro P h
  let C:=minimalGraphSeparationHarnackConstant
  have c1:1≤C:=sector_harnack_constant_one_le
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step D flat normal
  obtain ⟨L,lp,cost⟩:=for_any_two_universal_growth_factors_a_linear_log_radius_absorbs_all_iterated_disk_costs_and_keeps_actual_height_below_the_five_eighths_physical_power a1 c1
  refine ⟨L,lp,B,bp,d,dp,?_⟩
  intro x xr nf R ε big low N np T _ p u θ dat
  have rp:0<R:=bp.trans big
  have er:0<ε*R:=mul_pos low.1 rp
  have cn:0≤C^N:=pow_nonneg (zero_le_one.trans c1) _
  have an:0≤A^N:=pow_nonneg (zero_le_one.trans a1) _
  obtain ⟨F,center,more⟩:=step x xr nf N N np np p θ (fun t=>by simpa only [pow_two] using (dat t).2.2.1) (by
    intro t
    obtain ⟨mem,ul,_,rad,hp,ub⟩:=dat t
    obtain ⟨un,ac,_⟩:=cost N (u t) ul
    have eq:Real.exp (-(N:ℝ))*‖P (p t)‖=R*Real.exp (u t-(N:ℝ)):=by rw [rad,←mul_left_comm,←Real.exp_add];congr 2;ring
    have ex:=Real.one_le_exp_iff.mpr (sub_nonneg.mpr un)
    refine ⟨mem,eq ▸ big.trans_le (le_mul_of_one_le_right rp.le ex),hp,?_⟩
    rw [eq]
    calc
      A^N*(C^N*h (p t)) ≤ A^N*(C^N*(ε*R*Real.exp (u t/2))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ub cn) an
      _ = (ε*R)*(A^N*(C^N*Real.exp (u t/2))):=by ring
      _ ≤ (ε*R)*Real.exp (u t-N):=mul_le_mul_of_nonneg_left ac er.le
      _ < d*(R*Real.exp (u t-N)):=by rw [mul_assoc];exact mul_lt_mul_of_pos_right low.2 (mul_pos rp (Real.exp_pos _)))
  refine ⟨F,center,?_⟩
  intro t
  obtain ⟨m,pr,hp,ub⟩:=more t
  refine ⟨m,pr,hp,ub.trans ?_⟩
  calc
    C^N*h (p t) ≤ C^N*(ε*R*Real.exp (u t/2)):=mul_le_mul_of_nonneg_left (dat t).2.2.2.2.2 cn
    _ = (ε*R)*(C^N*Real.exp (u t/2)):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (cost N (u t) (dat t).2.1).2.2 er.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth
