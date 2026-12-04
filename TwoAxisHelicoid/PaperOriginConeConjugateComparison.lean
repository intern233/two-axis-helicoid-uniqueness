import TwoAxisHelicoid.PaperBoundedInwardFluxComparison
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- On a leaf closed in the strict positive halfspace, a conical bound
near the origin extends over every bounded polar cap. -/
theorem positive_leaf_compact_polar_flux_bounds {W:Set E3} (m:E3)(F:E3→ℝ)
    (closedSide:∀y∈closure W,0 < inner ℝ y m → y∈W) (ct:ContinuousOn F W)
    {η r C:ℝ} (ep:0<η) (rp:0<r)
    (small:∀y∈W,‖y‖≤r→η*‖y‖≤ inner ℝ y m→|F y|≤C):
    ∀R:ℝ,∃B:ℝ,∀y∈W,‖y‖≤R→η*‖y‖≤ inner ℝ y m→|F y|≤B:=by
  intro R
  let K:=closedBall (0:E3) R ∩ closure W ∩ {y:E3|η*r≤ inner ℝ y m}
  have ck:IsCompact K:=((isCompact_closedBall (0:E3) R).inter_right isClosed_closure).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have kw:K⊆W:=fun y hy=>closedSide y hy.1.2 ((mul_pos ep rp).trans_le hy.2)
  obtain ⟨B,bd⟩:=(ck.image_of_continuousOn (ct.abs.mono kw)).bddAbove
  refine ⟨max C B,?_⟩
  intro y yw yr high
  by_cases core:‖y‖≤r
  · exact (small y yw core high).trans (le_max_left _ _)
  · have inc:y∈K:=⟨⟨mem_closedBall_zero_iff.mpr yr,subset_closure yw⟩,(mul_le_mul_of_nonneg_left (not_le.mp core).le ep.le).trans high⟩
    exact (bd (mem_image_of_mem _ inc)).trans (le_max_right _ _)

/-- Inward transport and compact caps reduce boundedness on all
spatial balls to boundedness on the positive cone at the origin. -/
theorem compare_conjugate_on_balls_to_origin_cone {W:Set E3}(m:E3)(P:E3→L[ℝ]ℂ)(F:E3→ℝ)
    (np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|) (unit:‖m‖=1)
    (side:∀y∈W,0 < inner ℝ y m)(closedSide:∀y∈closure W,0 < inner ℝ y m→y∈W)(ct:ContinuousOn F W)
    {θ:ℝ}(tp:0<θ)
    (step:∀y∈W,inner ℝ y m<θ*‖P y‖→∃z∈W,
      ‖P z‖=Real.exp (-1/2)*‖P y‖ ∧ (3/4:ℝ)*inner ℝ y m ≤ inner ℝ z m ∧
      inner ℝ z m≤(5/4:ℝ)*inner ℝ y m ∧ |F y-F z|≤4*‖P y‖):
    ∃η:ℝ,0<η ∧ (∀r:ℝ,0<r→∀C:ℝ,(∀y∈W,‖y‖≤r→η*‖y‖≤ inner ℝ y m→|F y|≤C) →
      ∀R:ℝ,∃B:ℝ,∀y∈W,‖y‖≤R→|F y|≤B):=by
  let η:=θ/(θ+1)
  have ep:0<η:=div_pos tp (by linarith)
  refine ⟨η,ep,?_⟩
  intro r rp C small
  have cap:=positive_leaf_compact_polar_flux_bounds m F closedSide ct ep rp small
  let h(y:E3):=inner ℝ y m
  let p(y:E3):=‖P y‖
  have high(R:ℝ):∃D:ℝ,∀y∈W,p y≤R→h y≤R→θ*p y≤h y→|F y|≤D:=by
    obtain ⟨D,bd⟩:=cap (2*R)
    refine ⟨D,?_⟩
    intro y yw py yy cone
    have space:‖y‖≤p y+h y:=by simpa only [p,h,abs_of_pos (side y yw)] using split y
    apply bd y yw (by linarith)
    change (θ/(θ+1))*‖y‖≤h y
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left space tp.le]
  have qsmall:Real.exp (-1/2)<(3/4:ℝ):=by
    rw [show (-1:ℝ)/2= -(1/2:ℝ) by ring,Real.exp_neg]
    apply (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    linarith [Real.add_one_le_exp (1/2:ℝ)]
  have comparison:=bounded_cylinder_flux_from_bounded_polar_caps W h p F tp (Real.exp_pos _) qsmall
    (by linarith) (by norm_num:0≤(5/4:ℝ)) side (fun y _=>norm_nonneg (P y)) high step
  intro R
  obtain ⟨B,bd⟩:=comparison R
  refine ⟨B,?_⟩
  intro y yw yr
  have hh:=abs_real_inner_le_norm y m
  rw [abs_of_pos (side y yw),unit,mul_one] at hh
  exact bd y yw ((np y).trans yr) (hh.trans yr)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compare_conjugate_on_balls_to_origin_cone
