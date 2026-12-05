import TwoAxisHelicoid.PaperArbitraryContinuousFamiliesOfRadialDisplacementsWithinTheActualEquatorialGraphDisksHaveOneJointOriginalMaterialLiftThroughEverySpecifiedSeedWithUniformPhysicalHeightControl
import TwoAxisHelicoid.PaperStrictPhysicalHeightOrderAtOneMarkPropagatesAcrossEveryConnectedParameterSetOfShallowTruePrimaryLiftsWithTheSamePlaneProjection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The target projected radius is fixed, independent of the seed. This
makes the transition jointly continuous even when a seed family spans many
turns and has small variations in its physical radius. -/
theorem one_joint_radial_transport_of_a_whole_family_of_shallow_material_disks_returns_every_endpoint_to_the_same_normalized_spherical_shell_and_angular_band_for_the_next_nearby_frame
    {M T:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][TopologicalSpace T]
    (Y:M→E3)(yc:Continuous Y){m m':E3}(unit:‖m‖=1)(base:T→M)(bc:Continuous base)
    {d:ℝ}(dp:0<d)(ds:d≤1/64):
    let h:=d/32
    let k:=1+d/8
    let η:=h/32
    let P:=concentrationPlaneProjection unit
    let H:=fun p:M=>inner ℝ (Y p) m
    let v:=fun y:T=>P (Y (base y))
    (‖m-m'‖<h*d/32 ∨ ‖m+m'‖<h*d/32) →
    (∀y:T,‖Y (base y)‖∈Icc 1 (1+h) ∧ |H (base y)|≤h) →
    (∀y:T,∃F:ℂ→M,ContinuousOn F (ball (v y) d) ∧ F (v y)=base y ∧
      (∀w∈ball (v y) d,dist (Y (F w)) (Y (base y))<5*d ∧ P (Y (F w))=w) ∧
      ∀w∈ball (v y) d,∀w'∈ball (v y) d,|H (F w)-H (F w')|≤η*dist w w') →
    ∃G:C(unitInterval×T,M),(∀y,G (0,y)=base y) ∧
      (∀(t:unitInterval) (y:T),P (Y (G (t,y)))=AffineMap.lineMap (v y) ((k/‖v y‖) • v y) (t:ℝ) ∧
        G (t,y)∈OriginalProjectionChartRegion (P ∘ Y) ∧ dist (Y (G (t,y))) (Y (base y))<5*d ∧
        |H (G (t,y))-H (base y)|≤η*d) ∧
      ∀y,(‖k⁻¹ • Y (G (1,y))‖∈Icc 1 (1+h)) ∧ |inner ℝ (k⁻¹ • Y (G (1,y))) m'|≤h := by
  intro h k η P H v frames seeds disks
  have hp:0<h:=by dsimp [h];positivity
  have ep:0<η:=by dsimp [η];positivity
  have kp:0<k:=by dsimp [k];positivity
  have k2:k≤2:=by dsimp [k];linarith
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
  have split(q:M):‖Y q‖≤‖P (Y q)‖+|H q|:=by
    calc ‖Y q‖=‖concentrationPlaneInclusion unit (P (Y q))+H q • m‖:=congrArg norm (dec (Y q)).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties unit).2.2.2,norm_smul,unit,mul_one,Real.norm_eq_abs])
  have lv(y:T):1-h≤‖v y‖:=by
    have L:=split (base y)
    change ‖Y (base y)‖≤‖v y‖+|H (base y)| at L
    linarith only [L,(seeds y).1.1,(seeds y).2]
  have uv(y:T):‖v y‖≤1+h:=((concentrationPlaneProjection_properties unit).2.2.1 _).trans (seeds y).1.2
  have vp(y:T):0<‖v y‖:=by have lo:=lv y;dsimp [h] at lo;linarith
  let z:=fun y:T=>(k/‖v y‖) • v y
  have vc:Continuous v:=P.continuous.comp (yc.comp bc)
  have zc:Continuous z:=(continuous_const.div vc.norm (fun y=>(vp y).ne')).smul vc
  have zk(y:T):‖z y‖=k:=by dsimp only [z];rw [norm_smul,Real.norm_of_nonneg (div_pos kp (vp y)).le,div_mul_cancel₀ _ (vp y).ne']
  have small(y:T):dist (z y) (v y)<d:=by
    have less:‖v y‖<k:=by have b:=uv y;dsimp [h,k] at *;linarith only [b,dp]
    have mulPos:0<k/‖v y‖-1:=sub_pos.mpr ((one_lt_div (vp y)).mpr less)
    rw [dist_eq_norm,show z y-v y=(k/‖v y‖-1) • v y by dsimp only [z];rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg mulPos.le,sub_mul,div_mul_cancel₀ _ (vp y).ne',one_mul]
    have b:=lv y
    dsimp [h,k] at b ⊢;linarith
  obtain ⟨G,g0,law⟩:=continuous_seed_families_of_actual_projected_material_disks_realize_all_continuously_prescribed_planar_endpoint_displacements_with_one_joint_lift_and_the_same_physical_height_budget Y yc unit base bc z zc dp ep small disks
  refine ⟨G,g0,law,?_⟩
  intro y
  let q:=G (1,y)
  have project:P (Y q)=z y:=by simpa only [show ((1:unitInterval):ℝ)=1 from rfl,AffineMap.lineMap_apply_one] using (law 1 y).1
  have sizeP:‖P (Y q)‖=k:=project ▸ zk y
  have dh:|H q-H (base y)|≤η*d:=(law 1 y).2.2.2
  have old:|H q|≤h+η*d:=by
    have tri:=abs_add_le (H q-H (base y)) (H (base y));rw [sub_add_cancel] at tri
    linarith only [tri,dh,(seeds y).2]
  have normLow:k≤‖Y q‖:=sizeP ▸ (concentrationPlaneProjection_properties unit).2.2.1 _
  have normHigh:‖Y q‖≤k*(1+h):=by
    have b:=split q;rw [sizeP] at b
    dsimp [k,η] at b ⊢
    dsimp only [η] at old
    nlinarith only [b,old,mul_pos hp dp]
  have unitShell:‖k⁻¹ • Y q‖∈Icc 1 (1+h):=by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr kp).le,←div_eq_inv_mul]
    exact ⟨(le_div_iff₀ kp).mpr (by simpa only [one_mul] using normLow),(div_le_iff₀ kp).mpr (by simpa only [mul_comm k] using normHigh)⟩
  have c2:‖k⁻¹ • Y q‖≤2:=unitShell.2.trans (by dsimp [h];linarith)
  let w:=k⁻¹ • Y q
  have first:|inner ℝ w m|≤(h+η*d)/k:=by
    change |inner ℝ (k⁻¹ • Y q) m|≤_
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr kp),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left old (inv_pos.mpr kp).le
  have angle:|inner ℝ w m'|≤|inner ℝ w m|+2*(h*d/32):=by
    rcases frames with near|near
    · have cs:=abs_real_inner_le_norm w (m-m')
      rw [inner_sub_right,abs_sub_comm] at cs
      have b:‖w‖*‖m-m'‖≤2*(h*d/32):=mul_le_mul c2 near.le (norm_nonneg _) (by norm_num)
      have tri:=abs_add_le (inner ℝ w m'-inner ℝ w m) (inner ℝ w m)
      rw [sub_add_cancel] at tri;linarith only [cs,b,tri]
    · have cs:=abs_real_inner_le_norm w (m+m')
      rw [inner_add_right] at cs
      have b:‖w‖*‖m+m'‖≤2*(h*d/32):=mul_le_mul c2 near.le (norm_nonneg _) (by norm_num)
      have tri:=abs_add_le (inner ℝ w m+inner ℝ w m') (-inner ℝ w m)
      rw [←sub_eq_add_neg,add_sub_cancel_left,abs_neg] at tri;linarith only [cs,b,tri]
  have budget:(h+η*d)/k+2*(h*d/32)≤h:=by
    apply le_sub_iff_add_le.mp
    apply (div_le_iff₀ kp).2
    have kBound:k≤3/2:=by dsimp [k];linarith
    have cash:=mul_le_mul_of_nonneg_left kBound (show 0≤2*(h*d/32) by positivity)
    dsimp [k,η] at cash ⊢
    nlinarith only [cash,mul_pos hp dp]
  exact ⟨unitShell,angle.trans ((add_le_add first (le_refl _)).trans budget)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_joint_radial_transport_of_a_whole_family_of_shallow_material_disks_returns_every_endpoint_to_the_same_normalized_spherical_shell_and_angular_band_for_the_next_nearby_frame
