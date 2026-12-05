import TwoAxisHelicoid.PaperEveryActualPointedZoomAtAnAlignedMacroscopicSpiralCoreHasUniformReciprocalCurvatureControlThroughoutItsEntireUnboundedEquatorialCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every escaping direction of genuinely large radius times curvature stays uniformly
away from the equator selected by a macroscopic spiral. This applies to the actual
sampled-curvature predicate of the pointed cone theorem. -/
theorem all_asymptotic_directions_of_pointed_large_radius_times_curvature_seeds_have_a_uniform_axial_component
    (Q:E3→ℝ→Prop)(n:E3){γ D:ℝ}(gp:0<γ)
    (cone:∀x:E3,D<‖x‖ → |inner ℝ x n|<γ*‖x‖ → ∀k:ℝ,Q x k→γ*‖x‖*k≤1)
    {x:ℕ→E3}{k:ℕ→ℝ}{e:E3}(far:Tendsto (fun i=>‖x i‖) atTop atTop)
    (axis:Tendsto (fun i=>‖x i‖⁻¹ • x i) atTop (𝓝 e))
    (growth:Tendsto (fun i=>‖x i‖*k i) atTop atTop)(samples:∀i,Q (x i) (k i)):
    γ≤|inner ℝ e n|:=by
  by_contra! flat
  have angle:=((axis.inner tendsto_const_nhds).abs).eventually_lt_const flat
  have big:∀ᶠ i in atTop,1<γ*(‖x i‖*k i):=(Tendsto.const_mul_atTop gp growth).eventually_gt_atTop 1
  obtain ⟨i,small,large,dp,above⟩:=(angle.and (big.and ((far.eventually_gt_atTop 0).and (far.eventually_gt_atTop D)))).exists
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr dp),←div_eq_inv_mul] at small
  have impossible:=cone _ above ((div_lt_iff₀ dp).mp small) _ (samples i)
  linarith only [impossible,show 1<γ*‖x i‖*k i by simpa only [mul_assoc] using large]

/-- An escaping positive axial direction with large radius times curvature posts
unbounded curvature-height product above every fixed translated plane. -/
theorem positive_projected_direction_of_escaping_radially_large_curvature_seeds_has_unbounded_translated_height_times_curvature
    {x:ℕ→E3}{k:ℕ→ℝ}{e n:E3}(far:Tendsto (fun i=>‖x i‖) atTop atTop)
    (axis:Tendsto (fun i=>‖x i‖⁻¹ • x i) atTop (𝓝 e))
    (growth:Tendsto (fun i=>‖x i‖*k i) atTop atTop)(pos:0 < inner ℝ e n)(H:ℝ):
    Tendsto (fun i=>(inner ℝ (x i) n-H)*k i) atTop atTop:=by
  let a:=inner ℝ e n/2
  have ap:0<a:=half_pos pos
  have val:Tendsto (fun i=>inner ℝ (‖x i‖⁻¹ • x i) n-H/‖x i‖) atTop (𝓝 (inner ℝ e n)):=by
    simpa only [sub_zero] using (axis.inner tendsto_const_nhds).sub (tendsto_const_nhds.div_atTop far)
  have high:=val.eventually_const_lt (half_lt_self pos)
  apply tendsto_atTop_mono' atTop _ (Tendsto.const_mul_atTop ap growth)
  filter_upwards [high,far.eventually_gt_atTop 0,growth.eventually_ge_atTop 0] with i hi dp prod
  have lower:a<(inner ℝ (x i) n-H)/‖x i‖:=by
    simpa only [real_inner_smul_left,←div_eq_inv_mul,sub_div] using hi
  calc a*(‖x i‖*k i)≤((inner ℝ (x i) n-H)/‖x i‖)*(‖x i‖*k i):=mul_le_mul_of_nonneg_right lower.le prod
       _=(inner ℝ (x i) n-H)*k i:=by field_simp [dp.ne']

/-- Two antipodal escaping directions carrying large radius times actual curvature
must supply both an upper and a lower escaping curvature sequence, for every translated
plane perpendicular to the aligned macroscopic normal. -/
theorem two_antipodal_pointed_high_curvature_directions_force_both_signs_of_unbounded_translated_height_times_curvature
    (Q:E3→ℝ→Prop)(n:E3){γ D:ℝ}(gp:0<γ)
    (cone:∀x:E3,D<‖x‖ → |inner ℝ x n|<γ*‖x‖ → ∀k:ℝ,Q x k→γ*‖x‖*k≤1)
    {e:E3}
    (rays:∀v:E3,v=e ∨ v= -e → ∃(x:ℕ→E3)(k:ℕ→ℝ),Tendsto (fun i=>‖x i‖) atTop atTop ∧
      Tendsto (fun i=>‖x i‖⁻¹ • x i) atTop (𝓝 v) ∧ Tendsto (fun i=>‖x i‖*k i) atTop atTop ∧ ∀i,Q (x i) (k i)):
    γ≤|inner ℝ e n| ∧ ∀m:E3,m=n ∨ m= -n → ∃(x:ℕ→E3)(k:ℕ→ℝ),(∀i,Q (x i) (k i)) ∧
      ∀H:ℝ,Tendsto (fun i=>(inner ℝ (x i) m-H)*k i) atTop atTop:=by
  obtain ⟨x,k,far,axis,grow,sample⟩:=rays e (Or.inl rfl)
  have non:=all_asymptotic_directions_of_pointed_large_radius_times_curvature_seeds_have_a_uniform_axial_component Q n gp cone far axis grow sample
  refine ⟨non,?_⟩
  intro m sign
  have ne:inner ℝ e m≠0:=by
    rcases sign with rfl|rfl
    · exact abs_pos.mp (gp.trans_le non)
    · simpa only [inner_neg_right,neg_ne_zero] using (abs_pos.mp (gp.trans_le non))
  rcases lt_or_gt_of_ne ne with neg|pos
  · obtain ⟨y,j,f,b,g,s⟩:=rays (-e) (Or.inr rfl)
    refine ⟨y,j,s,?_⟩
    intro H
    exact positive_projected_direction_of_escaping_radially_large_curvature_seeds_has_unbounded_translated_height_times_curvature f b g (by simpa only [inner_neg_left,neg_pos] using neg : 0 < inner ℝ (-e) m) H
  · exact ⟨x,k,sample,positive_projected_direction_of_escaping_radially_large_curvature_seeds_has_unbounded_translated_height_times_curvature far axis grow pos⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_asymptotic_directions_of_pointed_large_radius_times_curvature_seeds_have_a_uniform_axial_component
#print axioms TwoAxisHelicoid.Paper.positive_projected_direction_of_escaping_radially_large_curvature_seeds_has_unbounded_translated_height_times_curvature
#print axioms TwoAxisHelicoid.Paper.two_antipodal_pointed_high_curvature_directions_force_both_signs_of_unbounded_translated_height_times_curvature

