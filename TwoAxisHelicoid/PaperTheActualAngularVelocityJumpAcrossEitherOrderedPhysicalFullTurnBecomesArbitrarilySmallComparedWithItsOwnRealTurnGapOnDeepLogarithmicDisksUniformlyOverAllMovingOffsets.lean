import TwoAxisHelicoid.PaperOnEveryDeepLogarithmicDiskOfTwoOrderedTrueShallowPhysicalMinimalSheetsTheFullGradientOfTheirGapIsArbitrarilySmallRelativeToTheirOwnCentralSeparation
import TwoAxisHelicoid.PaperAFullActualAngularTurnOfASmoothSmallSlopeMinimalLogarithmicHeightWithConsistentOrderSuppliesAGenuineCMSeparationPairWithGapTheAbsoluteMaterialHeightIncrement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem the_true_angular_velocity_jump_over_either_ordered_full_turn_is_bounded_on_a_log_disk_of_radius_four_to_the_k_by_a_universal_geometrically_decaying_factor_times_its_absolute_material_turn_gap
    (h:ℂ→ℝ)(w:ℂ)(k:ℕ):
    let p:=(2*Real.pi) • I
    let R:ℝ:=4^k
    let field:=fun q=>ContDiffAt ℝ ∞ h q ∧ coordinateMeanCurvature (logarithmicGraph h) q=0 ∧
      SublinearSepLogMinimal h q ∧ sublinearSepGradSq h q≤Real.exp (2*q.re)/4
    (∀q∈ball w R,field q ∧ field (q+p)) →
    ((∀q∈ball w R,h q<h (q+p)) ∨ (∀q∈ball w R,h (q+p)<h q)) →
    |fderiv ℝ h (w+p) I-fderiv ℝ h w I|≤4*sublinearSepSheetGradientConstant*angularVelocityOscillationFactor^k*|h (w+p)-h w|:=by
  intro p R field all order
  let j:=fun z:ℂ=>h (z+p)
  let S:=fun (f:ℂ→ℝ) z=>ContDiffAt ℝ ∞ f z ∧ coordinateMeanCurvature (logarithmicGraph f) z=0 ∧ SublinearSepLogMinimal f z ∧ sublinearSepGradSq f z≤Real.exp (2*z.re)/4
  have Rp:0<R:=by dsimp [R];positivity
  have pe:Complex.exp p=1:=by simpa only [p,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  have pr:p.re=0:=by simp [p]
  have graph:logarithmicGraph j=fun z=>logarithmicGraph h (z+p):=by funext z;simp only [logarithmicGraph,j,Complex.exp_add,pe,mul_one]
  have jf(q:ℂ)(hq:q∈ball w R):S j q:=by
    obtain ⟨smooth,mean,pde,est⟩:=(all q hq).2
    refine ⟨smooth.comp q (contDiffAt_id.add contDiffAt_const),?_,(a_pure_imaginary_translation_preserves_the_actual_logarithmic_minimal_graph_equation h p pr q).2 pde,?_⟩
    · rw [graph];simpa only [coordinateMeanCurvature,fderiv_comp_add_right,iteratedFDeriv_comp_add_right] using mean
    · simpa only [j,sublinearSepGradSq,fderiv_comp_add_right,add_re,pr,add_zero] using est
  let A:=4*sublinearSepSheetGradientConstant*angularVelocityOscillationFactor^k
  have an:0≤A:=mul_nonneg (mul_nonneg (by norm_num) sublinearSepSheetGradientConstant_pos.le) (pow_nonneg actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval.1.le k)
  have pair(f g:ℂ→ℝ)(sf:∀q∈ball w R,S f q)(sg:∀q∈ball w R,S g q)(o:∀q∈ball w R,f q<g q):
      |fderiv ℝ g w I-fderiv ℝ f w I|≤A*|g w-f w|:=by
    have raw:=on_a_true_log_disk_of_radius_four_to_the_k_the_full_gradient_of_the_strictly_positive_actual_gap_is_bounded_by_a_universal_geometric_factor_to_the_k_times_the_gap_itself f g w k (fun h hh q hq=>by rcases (show h=f ∨ h=g by simpa using hh) with eq|eq;exact eq ▸ sf q hq;exact eq ▸ sg q hq) o
    have ww:w∈ball w R:=mem_ball_self Rp
    rw [sublinearSepGradSq,fderiv_fun_sub ((sg w ww).1.differentiableAt (by simp)) ((sf w ww).1.differentiableAt (by simp))] at raw
    simp only [sub_apply] at raw
    have delta:0≤g w-f w:=(sub_pos.mpr (o w ww)).le
    rw [abs_of_nonneg delta]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg an delta)).mp
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans raw
  have hf(q:ℂ)(hq:q∈ball w R):S h q:=(all q hq).1
  rcases order with up|down
  · simpa only [j,fderiv_comp_add_right,A] using pair h j hf jf up
  · have rev:=pair j h jf hf down
    rw [abs_sub_comm (fderiv ℝ h w I),abs_sub_comm (h w)] at rev
    simpa only [j,fderiv_comp_add_right,A] using rev

theorem on_every_fixed_window_even_with_arbitrarily_moving_offsets_the_actual_physical_angular_velocity_jump_over_a_full_turn_divided_by_its_own_absolute_turn_gap_tends_uniformly_to_zero
    {ι:Type*}(l:Filter ι)(h:ι→ℂ→ℝ)(w:ι→ℂ):
    let p:=(2*Real.pi) • I
    let F:=fun i q=>ContDiffAt ℝ ∞ (h i) q ∧ coordinateMeanCurvature (logarithmicGraph (h i)) q=0 ∧ SublinearSepLogMinimal (h i) q ∧ sublinearSepGradSq (h i) q≤Real.exp (2*q.re)/4
    (∀T:ℝ,∀ᶠ i in l,(∀q∈ball (w i) T,F i q ∧ F i (q+p)) ∧
      ((∀q∈ball (w i) T,h i q<h i (q+p)) ∨ (∀q∈ball (w i) T,h i (q+p)<h i q))) →
    ∀R:ℝ,TendstoUniformlyOn (fun i z=>|fderiv ℝ (h i) ((w i+z)+p) I-fderiv ℝ (h i) (w i+z) I|/|h i ((w i+z)+p)-h i (w i+z)|) (fun _=>0) l (closedBall (0:ℂ) R):=by
  intro p F field R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  let θ:=angularVelocityOscillationFactor
  have fac:=actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval
  have Cpos:0<4*sublinearSepSheetGradientConstant:=mul_pos (by norm_num) sublinearSepSheetGradientConstant_pos
  have conv:Tendsto (fun k:ℕ=>θ^k) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one fac.1.le fac.2
  obtain ⟨k,rate⟩:=(conv.eventually_lt_const (div_pos ep Cpos)).exists
  have pay:4*sublinearSepSheetGradientConstant*θ^k<ε:=by simpa only [mul_comm (θ^k) _] using (lt_div_iff₀ Cpos).mp rate
  let T:ℝ:=4^k
  have Tp:0<T:=by dsimp [T];positivity
  filter_upwards [field (T+R+1)] with i batch z close
  let c:=w i+z
  have near:dist c (w i)≤R:=by simpa [c,dist_eq_norm] using mem_closedBall_zero_iff.mp close
  have sub:ball c T⊆ball (w i) (T+R+1):=by intro q hq;change dist q (w i)<_;linarith only [dist_triangle q c (w i),mem_ball.mp hq,near]
  have order:=batch.2.imp (fun up q hq=>up q (sub hq)) (fun down q hq=>down q (sub hq))
  have e:=the_true_angular_velocity_jump_over_either_ordered_full_turn_is_bounded_on_a_log_disk_of_radius_four_to_the_k_by_a_universal_geometrically_decaying_factor_times_its_absolute_material_turn_gap (h i) c k (fun q hq=>batch.1 q (sub hq)) order
  let D:=|h i (c+p)-h i c|
  have dp:0<D:=abs_pos.mpr (sub_ne_zero.mpr (order.elim (fun up=>(up c (mem_ball_self Tp)).ne') (fun down=>(down c (mem_ball_self Tp)).ne)))
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (div_nonneg (abs_nonneg _) dp.le)]
  exact ((div_le_iff₀ dp).mpr e).trans_lt pay
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_fixed_window_even_with_arbitrarily_moving_offsets_the_actual_physical_angular_velocity_jump_over_a_full_turn_divided_by_its_own_absolute_turn_gap_tends_uniformly_to_zero
