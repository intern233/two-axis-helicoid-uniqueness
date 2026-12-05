import TwoAxisHelicoid.PaperWithoutAnyTrueConicalWallContactTheFixedOuterPositiveSeedOfOneNonflatPrimaryLeafLiftsTheEntireUniversalCoverOfEveryInnerPuncturedAnnulusWithUniformQuarterTilt
import TwoAxisHelicoid.PaperOnAnySufficientlyWidePositiveMinimalLogarithmicGraphAroundAnIsolatedCenterTheCubeOfEachInnerRadiusControlsTheFourthPowerOfTheFixedOuterHeight
import TwoAxisHelicoid.PaperEveryContinuousActualPrimaryLeafLogarithmicSectionWithQuarterTiltOverAnyOpenSetAndAnyPhysicalCenterFormsAnOrderedMinimalGraphPairWithItsHorizontalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_sufficiently_shallow_positive_seed_of_a_nonflat_primary_leaf_near_a_true_nonzero_central_singularity_forces_an_actual_same_leaf_contact_with_the_conical_wall_within_a_universal_multiple_of_its_starting_radius
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∃K>1,∀ε>0,ε≤η → ∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 →
      ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let h:=fun z:E3=>inner ℝ (z-w) n
      ∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      K*‖P (x-w)‖<‖w‖/16 → h x∈Ioo (0:ℝ) (ε*‖P (x-w)‖) →
      ∃q∈D.atlas.leaf x,‖P (q-w)‖∈Ioo (0:ℝ) (K*‖P (x-w)‖) ∧ h q=ε*‖P (q-w)‖:=by
  classical
  obtain ⟨η,ep,lifts⟩:=if_a_true_low_primary_leaf_has_no_conical_wall_contact_then_one_fixed_outer_seed_lifts_the_entire_infinite_angular_cover_of_every_inner_annulus_without_a_scale_dependent_height_assumption D
  obtain ⟨W,wp,C,cp,rate⟩:=the_fourth_power_of_the_actual_outer_height_of_a_positive_minimal_logarithmic_graph_above_a_plane_is_bounded_by_the_cube_of_any_admissible_inner_radius
  let B:=Real.exp (W+1)
  have B1:1<B:=Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨η,ep,2*B,by linarith,?_⟩
  intro ε εp εs n w ws nz plane flat P h x xr gap curb shallow
  let _:=D.atlas.intrinsicLeafTopology xr
  let ρ:=‖P (x-w)‖
  have rp:0<ρ:=pos_of_mul_pos_right (shallow.1.trans shallow.2) εp.le
  have nproj:P (x-w)≠0:=norm_pos_iff.mp rp
  let ζ:=Complex.log (P (x-w))
  have base:P (x-w)=Complex.exp ζ:=(Complex.exp_log nproj).symm
  have realζ:ζ.re=Real.log ρ:=Complex.log_re _
  let θ:=ζ.im
  let z₀:ℂ:=⟨Real.log ρ,θ⟩
  have zEq:z₀=ζ:=Complex.ext realζ.symm rfl
  let R:=B*ρ
  have Rpos:0<R:=mul_pos (zero_lt_one.trans B1) rp
  have far:R<‖w‖/32:=by change 2*B*ρ<‖w‖/16 at curb;dsimp only [R];linarith
  have logR:Real.log R=Real.log ρ+W+1:=by dsimp only [R,B];rw [Real.log_mul (Real.exp_pos _).ne' rp.ne',Real.log_exp];ring
  by_contra missing
  have no:∀v∈D.atlas.leaf x,‖P (v-w)‖∈Ioo (0:ℝ) (2*R) → h v≠ε*‖P (v-w)‖:=by
    intro v hv vr eq
    apply missing
    exact ⟨v,hv,⟨vr.1,by change ‖P (v-w)‖<2*B*ρ;dsimp only [R] at vr;linarith only [vr.2,mul_assoc (2:ℝ) B ρ]⟩,eq⟩
  have decay:Tendsto (fun t:ℝ=>C*ε^4*ρ*t^3) (𝓝[>] 0) (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=C*ε^4*ρ)).mul ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x:=(0:ℝ)))).pow 3)
  have bound:∀ᶠ t in 𝓝[>] (0:ℝ),(h x)^4≤C*ε^4*ρ*t^3:=by
    filter_upwards [Ioo_mem_nhdsGT rp] with t rt
    have tl:=Real.log_lt_log rt.1 rt.2
    let a:=Real.exp (Real.log t-W-1)
    have ap:0<a:=Real.exp_pos _
    have loga:Real.log a=Real.log t-W-1:=Real.log_exp _
    have ar:a≤R:=(Real.log_le_log_iff ap Rpos).mp (by rw [loga,logR];linarith only [wp,tl])
    have br:ζ.re∈Icc (Real.log a) (Real.log R):=by rw [realζ,loga,logR];constructor <;> linarith only [wp,tl]
    obtain ⟨G,at0,all⟩:=lifts ε εp εs a R ap ar ws nz plane flat far x xr gap no ζ br base shallow
    let V:={z:ℂ|z.re∈Icc (Real.log a) (Real.log R)}
    let U:={z:ℂ|z.re∈Ioo (Real.log a) (Real.log R)}
    have op:IsOpen U:=continuous_re.isOpen_preimage _ isOpen_Ioo
    have inc:U⊆V:=fun _ hz=>⟨hz.1.le,hz.2.le⟩
    let Q:=fun z:ℂ=>if hz:z∈V then G ⟨z,hz⟩ else ⟨x,D.atlas.mem_leaf_self _⟩
    have vQ(z:ℂ)(m:z∈V):Q z=G ⟨z,m⟩:=dite_eq_left m
    have con:ContinuousOn Q U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (G.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun z:U=>inc z.property))).congr (fun z=>(vQ z (inc z.property)).symm)
    let H:=fun z:ℂ=>h (Q z).position
    have pair:=D.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero xr flat.1 w op Q con
      (fun z hz=>by rw [vQ z (inc hz)];exact (all ⟨z,inc hz⟩).1) (fun z hz=>by rw [vQ z (inc hz)];exact (all ⟨z,inc hz⟩).2.1.1)
      (fun z hz=>by rw [vQ z (inc hz)];exact (all ⟨z,inc hz⟩).2.2)
    let q:ℂ:=⟨Real.log t,θ⟩
    have guard:∀v∈segment ℝ q z₀,closedBall v W⊆U:=by
      intro v hv z hz
      obtain ⟨s,k,sn,kn,sum,ident⟩:=hv
      have alpha:Real.log t≤v.re:=by rw [←ident];simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,q,z₀];nlinarith only [mul_le_mul_of_nonneg_left tl.le kn,show (s+k)*Real.log t=Real.log t by rw [sum,one_mul]]
      have beta:v.re≤Real.log ρ:=by rw [←ident];simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,q,z₀];nlinarith only [mul_le_mul_of_nonneg_left tl.le sn,show (s+k)*Real.log ρ=Real.log ρ by rw [sum,one_mul]]
      have d:|z.re-v.re|≤W:=(Complex.abs_re_le_norm (z-v)).trans (by simpa only [mem_closedBall, dist_eq_norm] using hz)
      change z.re∈Ioo (Real.log a) (Real.log R)
      rw [loga,logR]
      exact ⟨by linarith only [alpha,(abs_le.mp d).1],by linarith only [beta,(abs_le.mp d).2]⟩
    have qv: q∈V:=inc (guard q (left_mem_segment ℝ _ _) (mem_closedBall_self wp.le))
    have zi:z₀∈V:=inc (guard z₀ (right_mem_segment ℝ _ _) (mem_closedBall_self wp.le))
    have height0:H z₀=h x:=by change h (Q z₀).position=h x;rw [vQ z₀ zi,at0 ⟨z₀,zi⟩ zEq]
    have small:H q≤ε*t:=by
      change h (Q q).position≤_
      rw [vQ q qv]
      have v:=(all ⟨q,qv⟩).2.1.2.le
      simpa only [Complex.norm_exp,q,Real.exp_log rt.1] using v
    have out:=rate pair rt.1 rt.2.le εp.le guard small
    change H z₀^4≤_ at out
    simpa only [height0] using out
  have endval:(h x)^4≤0:=le_of_tendsto_of_tendsto tendsto_const_nhds decay bound
  exact (pow_pos shallow.1 4).not_ge endval
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_shallow_positive_seed_of_a_nonflat_primary_leaf_near_a_true_nonzero_central_singularity_forces_an_actual_same_leaf_contact_with_the_conical_wall_within_a_universal_multiple_of_its_starting_radius
