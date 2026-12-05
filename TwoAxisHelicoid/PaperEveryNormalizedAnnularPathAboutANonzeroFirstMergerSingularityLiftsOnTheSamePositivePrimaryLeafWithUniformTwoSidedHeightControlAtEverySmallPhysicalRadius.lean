import TwoAxisHelicoid.PaperAtEveryDistanceFromANonzeroFirstMergerSingularityEachSufficientlyShallowPositivePointOfAnyPrimaryLeafHasOneTrueProjectedGraphOfProportionalRadiusWithTwoSidedHeightAndTangentSlopeBounds
import TwoAxisHelicoid.PaperAUniformTimeSubdivisionGluesLocalHeightControlledLiftsForArbitraryIndexedPhysicalPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem any_fixed_time_modulus_for_normalized_annular_paths_around_a_nonzero_central_singularity_gives_proportional_two_sided_height_control_for_actual_lifts_at_every_sufficiently_small_radius
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃c>0,∀τ>0,∃A>0,∃δ>0,∀{n w:E3},w∈D.P → w≠0 → ∀flat:IsFlatBlowdownPlane D.atlas n (inner ℝ w n),
      let P:=concentrationPlaneProjection flat.1
      let H:=fun z:E3=>inner ℝ (z-w) n
      ∀M σ:ℝ,0<σ → σ*(M+1)<‖w‖/8 →
      ∀β:C(unitInterval,ℂ),(∀t,1≤‖β t‖ ∧ ‖β t‖≤M) →
      (∀t b:unitInterval,dist t b<τ → dist (β t) (β b)<c) →
      ∀x∈D.L\D.P,P (x-w)=σ • β 0 → H x∈Ioo (0:ℝ) (δ*σ) →
      ∃γ:C(unitInterval,E3),γ 0=x ∧ ∀t,γ t∈D.atlas.leaf x ∧ P (γ t-w)=σ • β t ∧
        H x/A≤H (γ t) ∧ H (γ t)≤A*H x:=by
  classical
  obtain ⟨η,ep,c,cp,B,bp,chart⟩:=every_positive_sufficiently_shallow_primary_leaf_seed_near_one_nonzero_true_singularity_has_a_same_leaf_graph_of_proportional_radius_with_two_sided_height_and_small_tangent_slope D
  refine ⟨c,cp,?_⟩
  intro τ τp
  obtain ⟨k,_,glue⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths (ContinuousMap.id unitInterval) τp
  let a₀:=(k:ℝ)*Real.log 2
  let A:=Real.exp a₀
  let ρ:=min η 1
  have Ap:0<A:=Real.exp_pos _
  have ρp:0<ρ:=lt_min ep zero_lt_one
  have compare {u v:ℝ}(up:0<u)(vp:0<v)(le:Real.log u-Real.log v≤a₀):u≤A*v:=by
    have q:=Real.exp_le_exp.mpr (show Real.log u≤a₀+Real.log v by linarith only [le])
    simpa only [Real.exp_add,Real.exp_log up,Real.exp_log vp,A] using q
  refine ⟨A,Ap,ρ/A,div_pos ρp Ap,?_⟩
  intro n w ws nz flat P H M σ sp far β dims modulus x xr start small
  let rel:=fun (t:unitInterval) q=>q∈D.atlas.leaf x ∧ P (q-w)=σ • β t ∧ 0<H q
  have top:A*H x<ρ*σ:=by
    have q:H x<(ρ*σ)/A:=by linarith only [small.2,show (ρ/A)*σ=ρ*σ/A by ring]
    simpa only [mul_comm A] using (lt_div_iff₀ Ap).mp q
  have init:rel 0 x:=⟨D.atlas.mem_leaf_self _,start,small.1⟩
  obtain ⟨γ,g0,cover⟩:=glue rel (fun q=>Real.log (H q)) x (Real.log_nonneg (by norm_num: (1:ℝ)≤2)) init (by
    intro t q info cap
    obtain ⟨ql,pr,qp⟩:=info
    have short:H q<ρ*σ:=(compare qp small.1 (abs_le.mp cap).2).trans_lt top
    have norm:‖P (q-w)‖=σ*‖β t‖:=by rw [pr,norm_smul,Real.norm_of_nonneg sp.le]
    have low:σ≤dist q w:=by
      have v:σ*1≤σ*‖β t‖:=mul_le_mul_of_nonneg_left (dims t).1 sp.le
      have bound:‖P (q-w)‖≤‖q-w‖:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
      rw [norm] at bound
      simpa only [mul_one,dist_eq_norm] using v.trans bound
    have qsmall:H q<η*dist q w:=short.trans_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) sp.le).trans (mul_le_mul_of_nonneg_left low ep.le))
    have near:dist q w<‖w‖/8:=by
      have lim:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (q-w) 0
      change dist (q-w) 0≤dist (P (q-w)) (P 0)+|inner ℝ n (q-w)-inner ℝ n 0| at lim
      rw [map_zero,inner_zero_right,sub_zero,dist_zero_right,dist_zero_right,show inner ℝ n (q-w)=H q from real_inner_comm _ _,abs_of_pos qp,norm] at lim
      have a1:=mul_le_mul_of_nonneg_left (dims t).2 sp.le
      have a2:=mul_le_mul_of_nonneg_right (min_le_right η (1:ℝ)) sp.le
      change ‖q-w‖<_
      dsimp only [ρ] at short
      nlinarith only [lim,a1,a2,short,far]
    obtain ⟨G,proj,base,sec⟩:=chart ws nz flat q (D.atlas.leaf_subset_regular xr ql) near qp qsmall
    have same:D.atlas.leaf q=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) ql
    let U:=ball t τ
    have into(b:unitInterval)(hb:b∈U):σ • β b∈ball (P (q-w)) (c*dist q w):=by
      rw [pr,mem_ball,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg sp.le,←dist_eq_norm]
      exact (mul_lt_mul_of_pos_left (modulus b t (mem_ball.mp hb)) sp).trans_le (by linarith only [mul_le_mul_of_nonneg_left low cp.le])
    let u(b:U):ball (P (q-w)) (c*dist q w):=⟨σ • β b,into _ b.property⟩
    let f(b:unitInterval):E3:=if hb:b∈U then G (u ⟨b,hb⟩) else q
    have uc:Continuous u:=by
      apply Continuous.subtype_mk
      exact (continuous_const (y:=σ)).smul (β.continuous.comp continuous_subtype_val)
    have fc:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (G.continuous.comp uc).congr (fun b=>by simp [f,b.property])
    have ts:t∈U:=mem_ball_self τp
    refine ⟨f,fc,?_,?_⟩
    · rw [show f t=G (u ⟨t,ts⟩) from dite_eq_left ts];exact base _ pr.symm
    · intro b close
      have hb:b∈U:=close
      rw [show f b=G (u ⟨b,hb⟩) from dite_eq_left hb]
      let v:=u ⟨b,hb⟩
      obtain ⟨vl,_,lo,hi,_⟩:=sec v
      have vp:0<H (G v):=(half_pos qp).trans_le lo
      refine ⟨⟨same ▸ vl,proj v,vp⟩,?_⟩
      have one:=Real.log_le_log vp hi
      have two:=Real.log_le_log (half_pos qp) lo
      rw [Real.log_mul (by norm_num) qp.ne'] at one
      rw [Real.log_div qp.ne' (by norm_num)] at two
      change |Real.log (H (G v))-Real.log (H q)|≤Real.log 2
      exact abs_le.mpr ⟨by linarith only [two],by linarith only [one]⟩)
  refine ⟨γ,g0,?_⟩
  intro t
  obtain ⟨⟨mem,pr,hp⟩,line⟩:=cover t
  have lo:=compare small.1 hp (by linarith only [(abs_le.mp line).1])
  exact ⟨mem,pr,(div_le_iff₀ Ap).mpr ((mul_comm _ _).le.trans' lo),compare hp small.1 (abs_le.mp line).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_fixed_time_modulus_for_normalized_annular_paths_around_a_nonzero_central_singularity_gives_proportional_two_sided_height_control_for_actual_lifts_at_every_sufficiently_small_radius
