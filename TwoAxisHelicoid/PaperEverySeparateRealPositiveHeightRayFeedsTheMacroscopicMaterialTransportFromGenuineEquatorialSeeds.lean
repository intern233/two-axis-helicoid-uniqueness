import TwoAxisHelicoid.PaperRelativeConformalPunctureMotionAlongOneActualMaterialPathExcludesEveryAdditionalHighHeightHalfplaneBranch
import TwoAxisHelicoid.PaperEveryHighMaterialBranchDisjointFromTheTrueAxisHasUniformSublinearHeightAtInfinity
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval

/-- Every separate upper real-height ray of a genuine branch supplies
distant small-height seeds for physical transport, with centers
arbitrarily close to the true puncture. -/
theorem a_separate_original_positive_real_height_ray_supplies_all_required_low_material_transport_seeds
    {M:Set E3}(E:PuncturedComplexEnd M){m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (ray:ℝ→M)
    (attach:∀κ>0,∃R>0,∀p:M,R≤‖(p:E3)‖→κ*‖(p:E3)‖ ≤ inner ℝ (p:E3) m→
      p∈connectedComponentIn {v:M|(κ/2)*‖(p:E3)‖ < inner ℝ (v:E3) m} (ray (inner ℝ (p:E3) m)))
    {B:ℝ}(bp:0<B)(J:ℂ→M)(realH:∀w:ℂ,B<w.re→inner ℝ (J w:E3) m=w.re)
    (apart:∀w:ℂ,B<w.re→∀t:ℝ,B<t→J w∉connectedComponentIn {p:M|B < inner ℝ (p:E3) m} (ray t))
    (move:∀ε>0,∃A>0,∃δ>0,∀p:M,A≤‖P p‖→|inner ℝ m (p:E3)|≤δ*‖P p‖→
      ∃γ:C(unitInterval,M),γ 0=p ∧ ∀t:unitInterval,P (γ t:E3)=exp ((t:ℝ):ℂ)*P p ∧ γ t∈E.coord.source ∧ ‖E.coord (γ t)-E.coord p‖<ε*‖E.coord p‖):
    ∀θ>0,∀r>0,∀T:ℝ,∃t>T,∃γ:C(unitInterval,M),γ 0=J (t:ℂ) ∧ ‖E.coord (J (t:ℂ))‖<r ∧
      (∀u,γ u∈E.coord.source ∧ ‖E.coord (γ u)-E.coord (J (t:ℂ))‖<θ*‖E.coord (J (t:ℂ))‖) ∧
      (1/2)*‖P (J (t:ℂ):E3)‖≤‖P (γ 1:E3)-P (J (t:ℂ):E3)‖:=by
  intro θ θp r rp T
  obtain ⟨A,_,δ,dp,mover⟩:=move θ θp
  let h:=fun p:M=>inner ℝ (p:E3) m
  let V:=J '' {w:ℂ|B<w.re}
  have nonnegative:∀p∈V,0≤h p:=by rintro _ ⟨w,hw,rfl⟩;change 0 ≤ inner ℝ (J w:E3) m;rw [realH w hw];exact (bp.trans hw).le
  have apart':∀p∈V,p∉connectedComponentIn {q:M|B<h q} (ray (h p)):=by
    rintro _ ⟨w,hw,rfl⟩;apply apart w hw;change B < inner ℝ (J w:E3) m;rwa [realH w hw]
  obtain ⟨C,_,low⟩:=all_points_of_an_extra_upper_height_branch_have_uniformly_sublinear_height (Subtype.val:M→E3) h ray attach nonnegative apart' (min (δ/4) (1/4)) (lt_min (div_pos dp (by norm_num)) (by norm_num))
  have tail:∀ᶠ p:M in cocompact M,‖E.coord p‖<r:=(E.to_zero.norm.eventually_lt_const (by simpa only [norm_zero] using rp))
  obtain ⟨K,ck,small⟩:=mem_cocompact.mp tail
  obtain ⟨D,cap⟩:=ck.exists_bound_of_continuousOn (continuous_subtype_val:Continuous (Subtype.val:M→E3)).continuousOn
  let t:=max T (max B (max C (max (2*A) D)))+1
  have tb:T<t:=by dsimp [t];linarith only [le_max_left T (max B (max C (max (2*A) D)))]
  have maxlt:max B (max C (max (2*A) D))<t:=by dsimp [t];linarith only [le_max_right T (max B (max C (max (2*A) D)))]
  have bt:B<t:=(le_max_left _ _).trans_lt maxlt
  have cdt:max C (max (2*A) D)<t:=(le_max_right _ _).trans_lt maxlt
  have ct:C<t:=(le_max_left _ _).trans_lt cdt
  have atd:max (2*A) D<t:=(le_max_right _ _).trans_lt cdt
  let p:=J (t:ℂ)
  have hp:h p=t:=realH _ bt
  have high:t≤‖(p:E3)‖:=by rw [←hp];exact (real_inner_le_norm (p:E3) m).trans_eq (by rw [mu,mul_one])
  have outside:p∉K:=fun pk=>((le_max_right (2*A) D).trans_lt atd).not_ge (high.trans (cap _ pk))
  have lh:=low p (mem_image_of_mem J (show (t:ℂ)∈{w:ℂ|B<w.re} from bt)) (ct.le.trans high)
  have radial:‖(p:E3)‖≤‖P p‖+|h p|:=by
    have split:fixedNormalProjection m (p:E3)+inner ℝ (p:E3) m • m=(p:E3):=by rw [fixedNormalProjection_apply,projectedTangentVelocity,sub_add_cancel]
    simpa only [split,iso,norm_smul,Real.norm_eq_abs,mu,mul_one,h] using norm_add_le (fixedNormalProjection m (p:E3)) (inner ℝ (p:E3) m • m)
  have half:‖(p:E3)‖/2≤‖P p‖:=by
    have e:=mul_le_mul_of_nonneg_right (min_le_right (δ/4) (1/4:ℝ)) (norm_nonneg (p:E3))
    linarith only [lh,radial,e,norm_nonneg (p:E3)]
  have enough:A≤‖P p‖:=by linarith only [half,high,(le_max_left (2*A) D).trans_lt atd]
  have tight:|inner ℝ m (p:E3)|≤δ*‖P p‖:=by
    rw [real_inner_comm (p:E3) m]
    change |h p|≤_
    have e:=mul_le_mul_of_nonneg_right (min_le_left (δ/4) (1/4:ℝ)) (norm_nonneg (p:E3))
    have k:=mul_le_mul_of_nonneg_left half dp.le
    linarith only [lh,e,k,mul_nonneg dp.le (norm_nonneg (p:E3)),show δ*(‖(p:E3)‖/2)=2*((δ/4)*‖(p:E3)‖) by ring]
  obtain ⟨γ,root,path⟩:=mover p enough tight
  refine ⟨t,tb,γ,root,small outside,fun u=>(path u).2,?_⟩
  change (1/2)*‖P p‖≤‖P (γ 1:E3)-P p‖
  rw [(path 1).1]
  have ex:Complex.exp (((1:unitInterval):ℝ):ℂ)=((Real.exp 1:ℝ):ℂ):=by rw [Complex.ofReal_exp];rfl
  rw [ex,←sub_one_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]:0<Real.exp 1-1)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]) (norm_nonneg _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_separate_original_positive_real_height_ray_supplies_all_required_low_material_transport_seeds
