import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem two_unoriented_euclidean_planes_admit_one_global_orthogonal_identification_moving_each_horizontal_vector_by_at_most_twice_its_component_in_the_prescribed_true_normal_direction
    {e m:E3}(ue:‖e‖=1)(um:‖m‖=1):
    ∃J:E3≃ₗᵢ[ℝ]E3,(J e=m ∨ J e= -m) ∧ ∀v:E3,inner ℝ v e=0 →
      inner ℝ (J v) m=0 ∧ dist (J v) v≤2*|inner ℝ v m|:=by
  obtain ⟨n,sign,obt⟩:∃n:E3,(n=m ∨ n= -m) ∧ inner ℝ e n≤0:=by
    by_cases h:inner ℝ e m≤0
    · exact ⟨m,Or.inl rfl,h⟩
    · exact ⟨-m,Or.inr rfl,by rw [inner_neg_right];linarith⟩
  have un:‖n‖=1:=by rcases sign with rfl|rfl <;> simpa using um
  let d:=e-n
  let J: E3≃ₗᵢ[ℝ]E3:=(ℝ ∙ d)ᗮ.reflection
  have swap:J e=n:=Submodule.reflection_sub (ue.trans un.symm)
  have normD:1≤‖d‖:=by
    have sq:‖d‖^2=2-2*inner ℝ e n:=by change ‖e-n‖^2=_;rw [norm_sub_sq_real,ue,un];ring
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [sq,obt]
  have dp:0<‖d‖:=zero_lt_one.trans_le normD
  refine ⟨J,swap ▸ sign,?_⟩
  intro v hor
  have h:inner ℝ (J v) n=0:=by rw [←swap,J.inner_map_map];exact hor
  have va:|inner ℝ v m|=|inner ℝ d v|:=by
    change |inner ℝ v m|=|inner ℝ (e-n) v|
    rw [inner_sub_left,real_inner_comm v e,hor,zero_sub,abs_neg,real_inner_comm v n]
    rcases sign with rfl|rfl <;> simp
  have disp:J v-v= -(2:ℝ) • ((inner ℝ d v/‖d‖^2) • d):=by
    change (ℝ ∙ d)ᗮ.reflection v-v=_
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    rw [two_smul,show -(2:ℝ)=(-1)+(-1) by norm_num,add_smul,neg_one_smul]
    abel
  refine ⟨?_,?_⟩
  · rcases sign with rfl|rfl
    · exact h
    · simpa using h
  · rw [dist_eq_norm,disp,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,va]
    rw [abs_of_nonneg (sq_nonneg ‖d‖)]
    norm_num
    have eq:(|inner ℝ d v|/‖d‖^2)*‖d‖=|inner ℝ d v|/‖d‖:=by field_simp [dp.ne']
    have cap:|inner ℝ d v|/‖d‖≤|inner ℝ d v|:=div_le_self (abs_nonneg _) normD
    nlinarith only [eq,cap]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_unoriented_euclidean_planes_admit_one_global_orthogonal_identification_moving_each_horizontal_vector_by_at_most_twice_its_component_in_the_prescribed_true_normal_direction
