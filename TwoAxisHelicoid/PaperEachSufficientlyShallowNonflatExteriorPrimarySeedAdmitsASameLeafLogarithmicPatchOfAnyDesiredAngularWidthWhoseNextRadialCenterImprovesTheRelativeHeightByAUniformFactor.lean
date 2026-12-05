import TwoAxisHelicoid.PaperTheHeightOfEveryActualExteriorPrimaryLeafOnAnEntireFiniteLogarithmicDiskObeysAUniversalFourthRootGrowthBoundFromItsPhysicalSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L>0,∀V>0,∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℂ→E3,G 0=y ∧ ContinuousOn G (closedBall 0 (L+V)) ∧
        (∀z∈closedBall (0:ℂ) (L+V),G z∈D.atlas.leaf y ∧ P (G z)=Complex.exp z*P y ∧
          inner ℝ (G z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*inner ℝ y n)) ∧
        inner ℝ (G (L:ℂ)) n ≤ Real.exp (L/2)*inner ℝ y n := by
  intro P
  let C:=minimalGraphSeparationHarnackConstant
  let H:=C^2+2
  have hp:1<H:=by dsimp only [H];linarith only [sq_nonneg C]
  let L:=4*Real.log H
  have lp:0<L:=mul_pos (by norm_num) (Real.log_pos hp)
  have q:Real.exp (L/4)=H:=by rw [show L/4=Real.log H by dsimp only [L];ring,Real.exp_log (zero_lt_one.trans hp)]
  have fac:C^2*Real.exp (L/4)≤Real.exp (L/2):=by
    rw [show L/2=L/4+L/4 by ring,Real.exp_add,q]
    exact mul_le_mul_of_nonneg_right (show C^2≤H by dsimp only [H];linarith) (zero_lt_one.trans hp).le
  refine ⟨L,lp,?_⟩
  intro V vp
  obtain ⟨B,bp,d,dp,draw⟩:=the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed D flat normal (add_pos lp vp)
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr large nf low
  obtain ⟨G,center,cont,all⟩:=draw y yr large nf low
  have normL:‖(L:ℂ)‖=L:=by rw [Complex.norm_real,Real.norm_of_nonneg lp.le]
  have zin:(L:ℂ)∈closedBall (0:ℂ) (L+V):=by rw [mem_closedBall,dist_zero_right,normL];linarith
  have hz:=(all _ zin).2.2.2
  rw [normL] at hz
  exact ⟨G,center,cont,all,hz.trans (mul_le_mul_of_nonneg_right fac low.1.le)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin
