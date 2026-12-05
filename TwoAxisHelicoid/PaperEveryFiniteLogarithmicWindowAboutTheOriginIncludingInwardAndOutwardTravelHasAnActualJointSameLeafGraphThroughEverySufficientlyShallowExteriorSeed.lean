import TwoAxisHelicoid.PaperEveryEquicontinuousPrimaryPathFamilyAvoidingAFixedNormalizedInnerCylinderHasAJointTrueLogarithmicLiftWithAScaleInvariantStartingCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A compact logarithmic window may extend through any prescribed number
of turns and radial decades. The allowable seed height is independent of radius. -/
theorem every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|)
    (K:Set ℂ)(compact:IsCompact K){M:ℝ}(mp:0≤M)(right:∀z∈K,-M≤z.re):
    ∃B>0,∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    ∃F:C(K,E3),(∀z:K,z.val=0 → F z=y) ∧
      ∀z:K,F z∈D.atlas.leaf y ∧ P (F z)=Complex.exp z.val*P y ∧ inner ℝ (F z) n≤A*inner ℝ y n := by
  let _ :CompactSpace K:=isCompact_iff_compactSpace.mp compact
  let β:C(unitInterval×K,ℂ):=⟨fun u=>Complex.exp ((u.1.val:ℂ)*u.2.val),Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd))⟩
  have base(z:K):β (0,z)=1:=by simp [β]
  have ext(t:unitInterval)(z:K):Real.exp (-M)≤‖β (t,z)‖:=by
    change Real.exp (-M)≤‖Complex.exp _‖
    rw [Complex.norm_exp,Real.exp_le_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (right _ z.property) t.property.1,mul_le_mul_of_nonneg_right t.property.2 mp]
  obtain ⟨B,bp,ρ,rp,all⟩:=every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone (T:=K) D flat normal P pn split (Real.exp_pos (-M))
  obtain ⟨τ,τp,uniform⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous β.continuous) ρ rp
  obtain ⟨A,a1,d,dp,lift⟩:=all τ τp
  refine ⟨B,bp,A,a1,d,dp,?_⟩
  intro y yr far nf low
  obtain ⟨G,_,still,along⟩:=lift β base ext (fun z t u near=>uniform (by simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0≤dist t u)] using near : dist (t,z) (u,z)<τ)) y yr far nf low
  let F:C(K,E3):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F,fun z hz=>still z (fun t=>by simp [β,hz]) 1,?_⟩
  intro z
  obtain ⟨leaf,proj,upper⟩:=along 1 z
  exact ⟨leaf,by simpa [β,F] using proj,upper⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed
