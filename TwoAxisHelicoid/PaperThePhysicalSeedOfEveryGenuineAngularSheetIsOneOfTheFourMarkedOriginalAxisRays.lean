import TwoAxisHelicoid.PaperAllCenteredOriginalLogarithmicHalfStripsAgreeOnTheirEntireCommonPhysicalDomain
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PaperClippedHeightVariationOnLipschitzCurves
import TwoAxisHelicoid.PaperDistinctPhysicalAxisRayAngleGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- At the actual intersection of the two given straight lines their
unit directions span the tangent plane. Thus every transverse straight
seed of an isometric angular chart is exactly one of the two signs of
the other marked coordinate axis. -/
theorem the_real_seed_of_a_true_transverse_angular_chart_is_the_other_marked_coordinate_axis_up_to_sign
    {M:Set E3}(hM:IsEmbeddedMinimalPuncturedTorus M)
    (h1:∀t:ℝ,t • e1∈M)(h3:∀t:ℝ,t • e3∈M)
    {m u:E3}(axis:m=e1 ∨ m=e3)(line:∀t:ℝ,t • u∈M)(hu:inner ℝ m u=0)
    (P:E3→L[ℝ]ℂ)(pu:P u=1)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖):
    (m=e1 ∧ (u=e3 ∨ u= -e3)) ∨ (m=e3 ∧ (u=e1 ∨ u= -e1)):=by
  obtain ⟨N,gn⟩:=raw_punctured_torus_has_geometric_unit_normal hM
  have tan(v:E3)(hv:∀t:ℝ,t • v∈M):inner ℝ (N 0) v=0:=by
    have d:HasDerivAt (fun t:ℝ=>t • v) v 0:=by simpa only [one_smul] using! (hasDerivAt_id (0:ℝ)).smul_const v
    have n:=geometric_normal_perpendicular_to_scaled_real_curve gn zero_lt_one (fun t:ℝ=>t • v)
      (fun t=>by simpa only [inv_one,one_smul] using hv t) d.differentiableAt
    simpa only [inv_one,one_smul,zero_smul,d.deriv] using n
  have c0:(N 0) 0=0:=by simpa [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three] using tan e1 h1
  have c2:(N 0) 2=0:=by simpa [inner_eq_dot,e3,dotProduct,Fin.sum_univ_three] using tan e3 h3
  have c1:(N 0) 1≠0:=by
    intro no
    have all:N 0=0:=by apply PiLp.ext;intro k;fin_cases k <;> simp [c0,c2,no]
    have member:(0:E3)∈M:=by simpa only [zero_smul] using h1 0
    have one:=gn.unit 0 member
    rw [all,norm_zero] at one
    exact zero_ne_one one
  have y:u 1=0:=by
    have n:=tan u line
    simp only [inner_eq_dot,dotProduct,Fin.sum_univ_three,c0,c2,zero_mul,zero_add,add_zero] at n
    exact (mul_eq_zero.mp n).resolve_left c1
  have um:inner ℝ u m=0:=by rw [real_inner_comm];exact hu
  have fix:fixedNormalProjection m u=u:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,um,zero_smul,sub_zero]
  have un:‖u‖=1:=by calc ‖u‖=‖fixedNormalProjection m u‖:=congrArg norm fix.symm
                        _=‖P u‖:=iso u
                        _=1:=by rw [pu,norm_one]
  have scalar(v:E3)(vn:‖v‖=1)(t:ℝ)(repr:u=t • v):u=v ∨ u= -v:=by
    have a:|t|=1:=by simpa only [repr,norm_smul,vn,mul_one,Real.norm_eq_abs] using un
    by_cases pos:0≤t
    · rw [abs_of_nonneg pos] at a
      exact Or.inl (by rw [repr,a,one_smul])
    · rw [abs_of_neg (lt_of_not_ge pos)] at a
      have tt:t= -1:=by linarith only [a]
      exact Or.inr (by rw [repr,tt,neg_one_smul])
  rcases axis with rfl|rfl
  · have x:u 0=0:=by simpa [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three] using hu
    exact Or.inl ⟨rfl,scalar e3 (by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [←real_inner_self_eq_norm_sq,inner_eq_dot];norm_num [e3,dotProduct,Fin.sum_univ_three]) (u 2) (by apply PiLp.ext;intro k;fin_cases k <;> simp [e3,x,y])⟩
  · have z:u 2=0:=by simpa [inner_eq_dot,e3,dotProduct,Fin.sum_univ_three] using hu
    exact Or.inr ⟨rfl,scalar e1 (by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [←real_inner_self_eq_norm_sq,inner_eq_dot];norm_num [e1,dotProduct,Fin.sum_univ_three]) (u 0) (by apply PiLp.ext;intro k;fin_cases k <;> simp [e1,z,y])⟩

/-- The two signs are two distinct entries of the original four-ray
ideal mark enumeration, with equality of the entire actual rays. -/
theorem the_two_physical_transverse_rays_are_two_distinct_members_of_the_original_ideal_mark_enumeration
    {m u:E3}(label:(m=e1 ∧ (u=e3 ∨ u= -e3)) ∨ (m=e3 ∧ (u=e1 ∨ u= -e1))):
    ∃i j:Fin 4,i≠j ∧ (∀t:ℝ,t • u=physicalAxisRay i t) ∧ (∀t:ℝ,t • (-u)=physicalAxisRay j t):=by
  have ray0(t:ℝ):t • e1=physicalAxisRay 0 t:=by apply PiLp.ext;intro k;fin_cases k <;> simp [physicalAxisRay,e1]
  have ray1(t:ℝ):t • (-e1)=physicalAxisRay 1 t:=by apply PiLp.ext;intro k;fin_cases k <;> simp [physicalAxisRay,e1]
  have ray2(t:ℝ):t • e3=physicalAxisRay 2 t:=by apply PiLp.ext;intro k;fin_cases k <;> simp [physicalAxisRay,e3]
  have ray3(t:ℝ):t • (-e3)=physicalAxisRay 3 t:=by apply PiLp.ext;intro k;fin_cases k <;> simp [physicalAxisRay,e3]
  rcases label with ⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩
  · exact ⟨2,3,by decide,ray2,ray3⟩
  · exact ⟨3,2,by decide,ray3,by simpa only [neg_neg] using ray2⟩
  · exact ⟨0,1,by decide,ray0,ray1⟩
  · exact ⟨1,0,by decide,ray1,by simpa only [neg_neg] using ray0⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_real_seed_of_a_true_transverse_angular_chart_is_the_other_marked_coordinate_axis_up_to_sign
#print axioms TwoAxisHelicoid.Paper.the_two_physical_transverse_rays_are_two_distinct_members_of_the_original_ideal_mark_enumeration

