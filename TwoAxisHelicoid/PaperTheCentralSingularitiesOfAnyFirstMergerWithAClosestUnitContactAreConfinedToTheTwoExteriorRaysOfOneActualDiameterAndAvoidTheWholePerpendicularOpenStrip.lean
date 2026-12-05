import TwoAxisHelicoid.PaperBothRegularInteriorTracesOfAFirstMergerCloseOntoItsWholeCentralUnitCircleAndForceAGenuineUnitSingularityWithInteriorFreeOfNonzeroSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Once a central singularity is attained on the unit circle, every other nonzero
central singularity is on its opposite ray outside the unit circle. In particular
the entire open central strip perpendicular to that diameter is regular off zero. -/
theorem a_unit_central_singularity_of_minimum_radius_in_a_genuine_first_merger_forces_every_other_nonzero_central_singularity_onto_its_opposite_exterior_ray
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)
    (bound:∀x∈D.P,x≠0→inner ℝ x m=0→1≤‖x‖)
    {w:E3}(ws:w∈D.P)(wl:inner ℝ w m=0)(wu:‖w‖=1):
    (∀x∈D.P,inner ℝ x m=0→x=0 ∨ x=w ∨ ∃t:ℝ,1≤t ∧ x=(-t) • w) ∧
    (∀x:E3,x≠0→inner ℝ x m=0→|inner ℝ x w|<1→x∉D.P) := by
  have classify(x:E3)(xs:x∈D.P)(xl:inner ℝ x m=0):x=0 ∨ x=w ∨ ∃t:ℝ,1≤t ∧ x=(-t) • w:=by
    by_cases nz:x=0
    · exact Or.inl nz
    by_cases eq:x=w
    · exact Or.inr (Or.inl eq)
    obtain ⟨a',b,ap,bp,ab,z⟩:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them
      s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat ws xs wl xl (Ne.symm eq)
    have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
    have bne:b≠0:=by
      intro e
      have one:a'=1:=by linarith only [ab,e]
      exact wn (by simpa only [e,one,zero_smul,one_smul,add_zero] using z)
    have vec:b • x=-(a' • w):=eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    have ident:x=(-(b⁻¹*a')) • w:=by
      calc
        x = b⁻¹ • (b • x):=by rw [smul_smul,inv_mul_cancel₀ bne,one_smul]
        _ = -(b⁻¹ • (a' • w)):=by rw [vec,smul_neg]
        _ = _:=by rw [smul_smul,neg_smul]
    have nn:0≤b⁻¹*a':=mul_nonneg (inv_nonneg.mpr bp) ap
    have norm:‖x‖=b⁻¹*a':=by rw [ident,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg nn,wu,mul_one]
    exact Or.inr (Or.inr ⟨_,norm ▸ bound _ xs nz xl,ident⟩)
  refine ⟨classify,?_⟩
  intro x nz xl band xs
  rcases classify x xs xl with e|e|⟨t,te,et⟩
  · exact nz e
  · subst x;simp only [real_inner_self_eq_norm_sq,wu,one_pow,abs_one,lt_self_iff_false] at band
  · rw [et,real_inner_smul_left,real_inner_self_eq_norm_sq,wu,one_pow,mul_one,abs_neg,abs_of_nonneg (zero_le_one.trans te)] at band
    exact te.not_gt band
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_unit_central_singularity_of_minimum_radius_in_a_genuine_first_merger_forces_every_other_nonzero_central_singularity_onto_its_opposite_exterior_ray
