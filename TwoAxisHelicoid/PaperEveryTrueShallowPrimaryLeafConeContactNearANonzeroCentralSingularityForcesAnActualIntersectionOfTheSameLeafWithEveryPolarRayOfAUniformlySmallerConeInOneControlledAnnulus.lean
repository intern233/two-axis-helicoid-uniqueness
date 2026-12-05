import TwoAxisHelicoid.PaperAtEverySufficientlyShallowPrimaryLeafSeedAnyFixedLogarithmicDiskCenteredPreciselyAtThatSeedCarriesItsActualPositiveHeightPairedWithTheZeroPlaneOnTheEntireDisk
import TwoAxisHelicoid.PaperOnOneUniversalLogarithmicDiskAnyPositiveTrueMinimalSeparationAboveThePlaneAttainsOneFixedFractionOfItsCentralHeightOverRadiusOnEveryPolarRayWithinOneFullTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem any_low_conical_contact_of_a_nonflat_primary_leaf_near_a_nonzero_central_singularity_forces_true_intersections_with_every_single_ray_of_one_uniformly_shallower_cone_in_one_controlled_annulus
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃K>1,∃J>1,∃B>0,∃η>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 → ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let H:=fun z:E3=>inner ℝ (z-w) n
      ∀{x:E3},x∈D.L\D.P → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      let ρ:=‖P (x-w)‖
      0<ρ → B*ρ<‖w‖ → ∀δ∈Ioo (0:ℝ) η,H x=K*δ*ρ →
      ∀u:ℂ,‖u‖=1 → ∀d∈Icc δ (2*δ),∃q∈D.atlas.leaf x,∃r∈Icc ρ (J*ρ),P (q-w)=r • u ∧ H q=d*r:=by
  obtain ⟨L,lp,T,tp,K,kp,cross⟩:=on_one_universal_logarithmic_disk_a_positive_minimal_height_above_zero_attains_one_fixed_fraction_of_its_central_height_to_radius_ratio_on_each_polar_ray_within_one_full_turn
  obtain ⟨B,bp,m,mp,chart⟩:=every_fixed_logarithmic_disk_centered_exactly_at_a_true_low_nonflat_primary_seed_has_a_genuine_same_leaf_section_and_a_positive_minimal_separation_pair_through_that_seed D L lp
  have k0:=zero_lt_one.trans kp
  refine ⟨K,kp,Real.exp T,Real.one_lt_exp_iff.mpr tp,B,bp,m/K,div_pos mp k0,?_⟩
  intro n w ws nz plane flat P H x xr gap ρ rp near δ ds hseed u un d dr
  let _:=D.atlas.intrinsicLeafTopology xr
  let b:=Complex.log (P (x-w))
  have br:Real.exp b.re=ρ:=by rw [show b.re=Real.log ρ from Complex.log_re _,Real.exp_log rp]
  have angle:b.im=(P (x-w)).arg:=Complex.log_im _
  have eq:P (x-w)=Complex.exp b:=(Complex.exp_log (norm_pos_iff.mp rp)).symm
  have seed:H x∈Ioo (0:ℝ) (m*Real.exp b.re):=by
    rw [br,hseed]
    refine ⟨mul_pos (mul_pos k0 ds.1) rp,mul_lt_mul_of_pos_right ?_ rp⟩
    simpa only [mul_comm] using (lt_div_iff₀ k0).mp ds.2
  obtain ⟨Q,start,_,inv,pair⟩:=chart ws nz plane flat xr gap b eq (br ▸ near) seed
  let v:=fun z:ℂ=>H (Q z).position
  have atb:v b=K*δ*Real.exp b.re:=by change H (Q b).position=_;rw [start,br,hseed]
  let θ:=u.arg-b.im
  have tθ:|θ|≤2*Real.pi:=by
    have tri:=abs_sub (u.arg) b.im
    dsimp only [θ]
    calc |u.arg-b.im| ≤ |u.arg|+|b.im|:=tri
         _≤2*Real.pi:=by rw [angle];linarith only [Complex.abs_arg_le_pi u,Complex.abs_arg_le_pi (P (x-w))]
  obtain ⟨t,range,inside,hv⟩:=cross pair ds.1 atb θ tθ d dr
  let z:=b+(⟨t,θ⟩:ℂ)
  let r:=Real.exp z.re
  have rEq:r=Real.exp t*ρ:=by change Real.exp (b.re+t)=_;rw [Real.exp_add,br,mul_comm]
  have low:ρ≤r:=by rw [rEq];exact le_mul_of_one_le_left rp.le (Real.one_le_exp range.1)
  have high:r≤Real.exp T*ρ:=by rw [rEq];exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr range.2) rp.le
  have im:z.im=u.arg:=by change b.im+(u.arg-b.im)=_;ring
  have eu:Complex.exp ((u.arg:ℂ)*I)=u:=by simpa only [un,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u
  have coord:Complex.exp z=r • u:=by
    conv_lhs => rw [←Complex.re_add_im z,Complex.exp_add,←Complex.ofReal_exp,im,eu]
    rfl
  exact ⟨(Q z).position,(Q z).mem_leaf,r,⟨low,high⟩,(inv z inside).trans coord,hv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_low_conical_contact_of_a_nonflat_primary_leaf_near_a_nonzero_central_singularity_forces_true_intersections_with_every_single_ray_of_one_uniformly_shallower_cone_in_one_controlled_annulus
