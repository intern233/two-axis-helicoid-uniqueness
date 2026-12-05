import TwoAxisHelicoid.PaperPuncturedHalfspaceLocalComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- At a finite supporting-plane contact, a strictly one-sided minimal
surface has other spatial boundary points arbitrarily nearby. The local
charts need not extend through the contact. -/
theorem a_strictly_positive_minimal_surface_cannot_have_an_isolated_spatial_boundary_contact_at_the_origin
    {U : Set E3} (positive : ∀ x∈U, 0 < x 2) (contact : (0:E3)∈closure U)
    (charts : ∀ x∈U, ∃ (Y : ℂ→E3) (z:ℂ), Y z=x ∧ (∀ᶠ w in 𝓝 z, Y w∈U) ∧
      HarmonicAt Y z ∧ (inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧
      ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z)) :
    ∀ R>0, ∃ y∈closure U, y≠0 ∧ ‖y‖<R ∧ y∉U := by
  intro R rp
  by_contra none
  have fill (y:E3) (yc:y∈closure U) (yn:y≠0) (yr:‖y‖<R) : y∈U := by
    by_contra off
    exact none ⟨y,yc,yn,yr,off⟩
  let r := min (R/2) (1/2:ℝ)
  have rpos : 0<r := lt_min (half_pos rp) (by norm_num)
  have small : r<R := (min_le_left _ _).trans_lt (half_lt_self rp)
  have one : r<1 := (min_le_right _ _).trans_lt (by norm_num)
  have cp : Continuous (fun y:E3 => y 2) := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous
  let edge := sphere (0:E3) r ∩ closure U
  have he : IsCompact edge := (isCompact_sphere (0:E3) r).inter_right isClosed_closure
  obtain ⟨η,ep,lower⟩ : ∃ η>0, ∀ y∈edge, η≤y 2 := by
    rcases edge.eq_empty_or_nonempty with empty | nonempty
    · exact ⟨1,zero_lt_one,by simp [empty]⟩
    obtain ⟨b,hb,minb⟩ := he.exists_isMinOn nonempty cp.continuousOn
    have br : ‖b‖=r := mem_sphere_zero_iff_norm.mp hb.1
    have bn : b≠0 := norm_pos_iff.mp (br ▸ rpos)
    exact ⟨b 2,positive b (fill b hb.2 bn (br ▸ small)),minb⟩
  let V := {y:E3 | ‖y‖<r ∧ y 2<η/4}
  have vo : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt cp continuous_const)
  have v0 : (0:E3)∈V := by simp [V,rpos,ep]
  obtain ⟨u,uv,hu⟩ := (_root_.mem_closure_iff.mp contact) V vo v0
  change ‖u‖<r ∧ u 2<η/4 at uv
  have up := positive u hu
  have un : u≠0 := by intro eq;rw [eq] at up;exact (lt_irrefl 0) up
  let d := η/8
  have dp : 0<d := by dsimp [d];positivity
  let e := η/(4*(|Real.log ‖u‖|+1))
  have epos : 0<e := by dsimp [e];positivity
  have escale : e*(|Real.log ‖u‖|+1)=η/4 := by
    dsimp [e]
    field_simp [show |Real.log ‖u‖|+1≠0 by positivity]
  have ebd : e*(-Real.log ‖u‖)≤η/4 := escale ▸
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (by linarith : |Real.log ‖u‖| ≤ |Real.log ‖u‖|+1)) epos.le)
  let a := min (‖u‖/2) (Real.exp (-(η+1)/e))
  have ap : 0<a := lt_min (half_pos (norm_pos_iff.mpr un)) (Real.exp_pos _)
  have au : a<‖u‖ := (min_le_left _ _).trans_lt (half_lt_self (norm_pos_iff.mpr un))
  have high : η+1 ≤ e*(-Real.log a) := by
    have logbd := Real.log_le_log ap (show a≤Real.exp (-(η+1)/e) from min_le_right _ _)
    rw [Real.log_exp] at logbd
    have ht := (le_div_iff₀ epos).mp logbd
    linarith only [ht,show Real.log a*e= -(e*(-Real.log a)) by ring]
  let D := (closedBall (0:E3) r ∩ closure U) ∩ {y:E3|a≤‖y‖}
  have dk : IsCompact D := ((isCompact_closedBall _ _).inter_right isClosed_closure).inter_right
    (isClosed_le continuous_const continuous_norm)
  have ud : u∈D := ⟨⟨mem_closedBall_zero_iff.mpr uv.1.le,subset_closure hu⟩,au.le⟩
  let F := fun y:E3 => y 2+e*(-Real.log ‖y‖)-d*‖y‖^2
  have fc : ContinuousOn F D := by
    intro y hy
    have yn : ‖y‖≠0 := (ap.trans_le hy.2).ne'
    exact ((cp.continuousAt.add (continuousAt_const.mul
      ((Real.continuousAt_log yn).comp continuous_norm.continuousAt).neg)).sub
      (continuousAt_const.mul (continuous_norm.continuousAt.pow 2))).continuousWithinAt
  obtain ⟨b,bd,minb⟩ := dk.exists_isMinOn ⟨u,ud⟩ fc
  have rb : ‖b‖≤r := mem_closedBall_zero_iff.mp bd.1.1
  have bn : b≠0 := norm_pos_iff.mp (ap.trans_le bd.2)
  have bu := fill b bd.1.2 bn (rb.trans_lt small)
  have cheap : F b < η/2 := (minb ud).trans_lt (by
    dsimp [F];linarith only [uv.2,ebd,mul_nonneg dp.le (sq_nonneg ‖u‖)])
  have dsmall : d*‖b‖^2≤η/8 := by
    have bs : ‖b‖^2≤1 := by nlinarith [sq_nonneg (1-‖b‖),mul_self_le_mul_self (norm_nonneg b) (rb.trans one.le)]
    exact (mul_le_mul_of_nonneg_left bs dp.le).trans_eq (mul_one d)
  have inside : ‖b‖<r := lt_of_le_of_ne rb (by
    intro eq
    have hb := lower b ⟨mem_sphere_zero_iff_norm.mpr eq,bd.1.2⟩
    have lg := Real.log_nonpos (norm_nonneg b) (rb.trans one.le)
    change b 2+e*(-Real.log ‖b‖)-d*‖b‖^2<η/2 at cheap
    linarith only [cheap,hb,dsmall,mul_nonneg epos.le (neg_nonneg.mpr lg),ep])
  have outer : a<‖b‖ := lt_of_le_of_ne bd.2 (by
    intro eq
    have hi : η+1≤e*(-Real.log ‖b‖) := eq ▸ high
    change b 2+e*(-Real.log ‖b‖)-d*‖b‖^2<η/2 at cheap
    linarith only [cheap,hi,dsmall,positive b bu,ep])
  obtain ⟨Y,z,yz,into,harm,iso,inj⟩ := charts b bu
  have cy := harm.1.continuousAt
  have within : ∀ᶠ w in 𝓝 z, a<‖Y w‖ ∧ ‖Y w‖<r :=
    (cy.norm.eventually (Ioi_mem_nhds (show a<‖Y z‖ by rwa [yz]))).and (cy.norm.eventually (Iio_mem_nhds (show ‖Y z‖<r by rwa [yz])))
  have germ : (puncturedHalfspaceExhaustion ∘ Y)=ᶠ[𝓝 z] (fun w=> -Real.log ‖Y w‖) := by
    filter_upwards [within] with w hw
    have nw := hw.2.trans one
    have low : halfspaceHorizontalRadiusSq (Y w)≤1 := by
      nlinarith [horizontal_radius_sq_add_height (Y w),sq_nonneg (Y w 2),
        mul_self_le_mul_self (norm_nonneg (Y w)) nw.le]
    change max 0 (-Real.log ‖Y w‖)+max 0 (Real.log (max 1 (halfspaceHorizontalRadiusSq (Y w)))-2*(Y w 2)^2)=_
    rw [max_eq_right (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) nw.le)),max_eq_left low,Real.log_one,
      max_eq_left (by nlinarith [sq_nonneg (Y w 2)] : 0-2*(Y w 2)^2≤0),add_zero]
  apply punctured_halfspace_local_minimum_impossible harm iso inj (by rwa [yz]) (Or.inl germ) epos dp
  filter_upwards [into,within,germ] with w hU hw eq
  have member : Y w∈D := ⟨⟨mem_closedBall_zero_iff.mpr hw.2.le,subset_closure hU⟩,hw.1.le⟩
  change Y z 2+e*(puncturedHalfspaceExhaustion (Y z))-d*‖Y z‖^2≤
    Y w 2+e*(puncturedHalfspaceExhaustion (Y w))-d*‖Y w‖^2
  change puncturedHalfspaceExhaustion (Y w)=_ at eq
  have atz : puncturedHalfspaceExhaustion (Y z)= -Real.log ‖Y z‖ := germ.self_of_nhds
  rw [atz,eq,yz]
  exact minb member

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_strictly_positive_minimal_surface_cannot_have_an_isolated_spatial_boundary_contact_at_the_origin
