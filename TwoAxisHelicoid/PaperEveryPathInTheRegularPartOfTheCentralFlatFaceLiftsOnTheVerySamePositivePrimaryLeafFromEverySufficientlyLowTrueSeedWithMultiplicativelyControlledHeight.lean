import TwoAxisHelicoid.PaperEveryCompactSetOfRegularPointsInAnActualFirstMergerHasOnePositiveRadiusForTwoSidedHeightControlledHorizontalSectionsOfEveryNearbyLowPositiveLeafSeed
import TwoAxisHelicoid.PaperAUniformTimeSubdivisionGluesLocalHeightControlledLiftsForArbitraryIndexedPhysicalPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- The path can go round any puncture of the central face and can enter bounded physical regions. Every low seed lifts it inside its own fixed leaf, with a height bound proportional to that seed in both directions. -/
theorem FirstMergerRawBlowdown.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃C>0,∃d>0,∀y∈D.L\D.P,P y=P (β 0)→0<H y→H y<d→
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=P (β t) ∧ H y/C≤H (γ t) ∧ H (γ t)≤C*H y:=by
  classical
  intro P H
  obtain ⟨r,rp,graph⟩:=D.a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  let χ:C(unitInterval,ℂ):=⟨fun t=>P (β t),P.continuous.comp β.continuous⟩
  obtain ⟨k,_,glue⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths χ rp
  let c:ℝ:=(k:ℝ)*Real.log 2
  let C:=Real.exp c
  have Cp:0<C:=Real.exp_pos _
  let d:=r/C
  have dp:0<d:=div_pos rp Cp
  have compare {u v:ℝ}(up:0<u)(vp:0<v)(less:Real.log u-Real.log v≤c):u≤C*v:=by
    have h:Real.log u≤c+Real.log v:=by linarith only [less]
    have e:=Real.exp_le_exp.mpr h
    simpa only [Real.exp_add,Real.exp_log up,Real.exp_log vp,C] using e
  refine ⟨C,Cp,d,dp,?_⟩
  intro y yr exactProj yp low
  let rel:=fun (t:unitInterval) q=>q∈D.atlas.leaf y ∧ P q=χ t ∧ 0<H q
  have bound:C*H y<r:=by simpa only [mul_comm] using (lt_div_iff₀ Cp).mp low
  have lp:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have start:rel 0 y:=⟨D.atlas.mem_leaf_self y,exactProj,yp⟩
  obtain ⟨γ,g0,all⟩:=glue rel (fun z=>Real.log (H z)) y lp start (by
    intro t q info cap
    obtain ⟨member,project,hp⟩:=info
    have top:H q<r:=(compare hp yp (abs_le.mp cap).2).trans_lt bound
    have near:dist q (β t)<r:=by
      have a:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 q (β t)
      change _≤dist (P q) (χ t)+|H q-inner ℝ n (β t)| at a
      rw [project,dist_self,zero_add,level,sub_zero,abs_of_pos hp] at a
      exact a.trans_lt top
    obtain ⟨G,base,law⟩:=graph (β t) (mem_range_self _) q (D.atlas.leaf_subset_regular yr member) near hp top
    have same:D.atlas.leaf q=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint q y).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) member
    let U:=χ ⁻¹' ball (χ t) r
    let u(j:U):ball (P q) r:=⟨χ j.val,project ▸ j.property⟩
    let f(j:unitInterval):E3:=if hj:j∈U then G (u ⟨j,hj⟩) else q
    have uc:Continuous u:=Continuous.subtype_mk (χ.continuous.comp continuous_subtype_val) _
    have fc:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (G.continuous.comp uc).congr (fun j=>by simp [f,j.property])
    have ts:t∈U:=mem_ball_self rp
    refine ⟨f,fc,?_,?_⟩
    · rw [show f t=G (u ⟨t,ts⟩) from dite_eq_left ts]
      exact base _ project
    · intro j close
      have ju:j∈U:=mem_ball.mpr close
      rw [show f j=G (u ⟨j,ju⟩) from dite_eq_left ju]
      let z:=G (u ⟨j,ju⟩)
      obtain ⟨zl,pr,lo,hi⟩:=law (u ⟨j,ju⟩)
      have zp:0<H z:=(half_pos hp).trans_le lo
      refine ⟨⟨same ▸ zl,pr,zp⟩,?_⟩
      have one:=Real.log_le_log zp hi
      have two:=Real.log_le_log (half_pos hp) lo
      rw [Real.log_mul (by norm_num) hp.ne'] at one
      rw [Real.log_div hp.ne' (by norm_num)] at two
      change |Real.log (H z)-Real.log (H q)|≤Real.log 2
      exact abs_le.mpr ⟨by linarith only [two],by linarith only [one]⟩)
  refine ⟨γ,g0,?_⟩
  intro t
  obtain ⟨⟨mem,pr,hp⟩,line⟩:=all t
  have lo:=compare yp hp (by linarith only [(abs_le.mp line).1])
  exact ⟨mem,pr,(div_le_iff₀ Cp).mpr ((mul_comm _ _).le.trans' lo),compare hp yp (abs_le.mp line).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed

