import TwoAxisHelicoid.PaperEachNonflatPrimaryLeafHasOnePhysicalConjugateHeightWhoseSignedGraphFluxEquationsHoldOnEveryConnectedTrueLogarithmicSheet
import TwoAxisHelicoid.PaperGraphFluxCubicError
import TwoAxisHelicoid.PaperLogFluxErrorDecay
import Mathlib.Analysis.Complex.Convex
set_option maxHeartbeats 1100000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_the_two_whole_interleaved_exterior_quadrants_of_one_actual_positive_primary_leaf_the_same_global_conjugate_height_has_true_signed_logarithmic_flux_with_exponentially_integrable_errors
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃φ:E3→ℝ,ContinuousOn φ (D.atlas.leaf x) ∧ ∀T:ℝ,∀ε>0,∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧
      ∃Y Z:C(ℂ,E3),∃C>0,(∀z,Y z∈D.atlas.leaf x ∧ Z z∈D.atlas.leaf x) ∧
      (∀z:ℂ,0<z.re → 0<z.im/k → 0<H (Y (z+(k:ℂ)*I)) ∧ H (Y (z+(k:ℂ)*I))<H (Z z) ∧ H (Z z)<H (Y z) ∧ H (Y z)<ε*R*Real.exp (z.re/2)) ∧
      ∀G∈({Y,Z}:Set C(ℂ,E3)),∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z:ℂ,0<z.re → 0<z.im/k →
        let h:=H ∘ G
        let v:=φ ∘ G
        P (G z)=Complex.exp z*(R:ℂ) ∧ AnalyticAt ℝ (G:ℂ→E3) z ∧ ContDiffAt ℝ ∞ v z ∧
          |σ*fderiv ℝ v z 1+fderiv ℝ h z I| ≤ C*Real.exp (-z.re/2) ∧
          |σ*fderiv ℝ v z I-fderiv ℝ h z 1| ≤ C*Real.exp (-z.re/2) := by
  intro P H
  have act(q:E3):H q=inner ℝ q n:=real_inner_comm q n
  have nf:=gap _ ⟨xp,le_rfl⟩
  obtain ⟨φ,cφ,_,law⟩:=on_every_actual_nonflat_primary_leaf_one_single_physical_conjugate_height_controls_the_signed_flux_on_all_connected_logarithmic_sheets D flat xr nf
  obtain ⟨B,bp,d,dp,K,kp,smooth⟩:=every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height D flat normal
  refine ⟨φ,cφ,?_⟩
  intro T ε ep
  let δ:=min d ε
  have δp:0<δ:=lt_min dp ep
  obtain ⟨R,large,k,ak,Y,Z,land,data⟩:=each_actual_positive_primary_gap_leaf_contains_two_physical_logarithmic_quadrants_with_the_exact_exponential_projection_strict_consecutive_height_interleaving_and_square_root_growth D flat normal ws nz wh xr xp gap (max T B) δp
  have rp:0<R:=(le_max_right _ _).trans_lt large
  have rb:B<R:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt large
  let C:=(K*(δ*R))^3*Real.exp (3*(1/2))/R^2
  have cp:0<C:=by dsimp only [C];positivity
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  let U:Set ℂ:={z|0<z.re ∧ 0<z.im/k}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k))
  have con:IsPreconnected U:=by
    rcases lt_or_gt_of_ne kn with neg|pos
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|z.im<0}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff,not_lt_of_ge neg.le,neg,and_false,false_or,and_true,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|0<z.im}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff_of_pos_right pos,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  refine ⟨R,max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt large) rp,k,ak,Y,Z,C,cp,land,?_,?_⟩
  · intro z zx zy
    obtain ⟨_,_,hp,h₁,h₂,h₃⟩:=data z zx.le zy.le
    simp only [act]
    exact ⟨hp,h₁,h₂,h₃.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right d ε) rp.le) (Real.exp_pos _).le)⟩
  intro G mem
  have forms(z:ℂ)(zu:z∈U):P (G z)=Complex.exp z*(R:ℂ) ∧ 0<H (G z) ∧ H (G z)<δ*R*Real.exp (z.re/2):=by
    obtain ⟨py,pz,pos,h₁,h₂,h₃⟩:=data z zu.1.le zu.2.le
    rcases Set.mem_insert_iff.mp mem with rfl|h
    · exact ⟨py,act _ ▸ ((pos.trans h₁).trans h₂),act _ ▸ h₃⟩
    · have e:G=Z:=Set.mem_singleton_iff.mp h
      subst G
      exact ⟨pz,act _ ▸ pos.trans h₁,act _ ▸ h₂.trans h₃⟩
  have member(z:ℂ):G z∈D.atlas.leaf x:=by rcases Set.mem_insert_iff.mp mem with rfl|e;exact (land _).1;exact Set.mem_singleton_iff.mp e ▸ (land _).2
  have field(z:ℂ)(zu:z∈U):AnalyticAt ℝ (G:ℂ→E3) z ∧ ∀v:ℂ,|fderiv ℝ (H ∘ G) z v| ≤ K*H (G z)*‖v‖:=by
    obtain ⟨py,hp,ht⟩:=forms z zu
    have nr:‖P (G z)‖=Real.exp z.re*R:=by rw [py,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
    have wide:R≤‖G z‖:=by
      calc
        R ≤ Real.exp z.re*R:=le_mul_of_one_le_left rp.le (Real.one_le_exp_iff.mpr zu.1.le)
        _ ≤ _:=by rw [←nr];exact (concentrationPlaneProjection_properties flat.1).2.2.1 _
    have light:H (G z)<d*‖G z‖:=ht.trans_le (by
      calc
        δ*R*Real.exp (z.re/2) ≤ d*R*Real.exp z.re:=mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le) (Real.exp_le_exp.mpr (half_le_self zu.1.le)) (Real.exp_pos _).le (mul_nonneg dp.le rp.le)
        _ = d*‖P (G z)‖:=by rw [nr];ring
        _ ≤ _:=mul_le_mul_of_nonneg_left ((concentrationPlaneProjection_properties flat.1).2.2.1 _) dp.le)
    have near:∀ᶠ t in 𝓝 z,P (G t)=Complex.exp t*(R:ℂ):=by filter_upwards [op.mem_nhds zu] with t ht;exact (forms t ht).1
    obtain ⟨ag,_,_,grad⟩:=smooth x xr (by rwa [act]) G member _ (Complex.ofReal_ne_zero.mpr rp.ne') z (rb.trans_le wide) ⟨hp,light⟩ near
    exact ⟨ag,grad⟩
  obtain ⟨σ,sign,flux⟩:=law rp U op con G member (fun z hz=>⟨(forms z hz).1,(field z hz).1⟩)
  refine ⟨σ,sign,?_⟩
  intro z zx zy h v
  have zu:z∈U:=⟨zx,zy⟩
  obtain ⟨pr,pos,ht⟩:=forms z zu
  obtain ⟨ag,grad⟩:=field z zu
  obtain ⟨sv,fx,fy⟩:=flux z zu
  have rad:0<‖Complex.exp z*(R:ℂ)‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne')))
  obtain ⟨ex,ey⟩:=log_minimal_graph_flux_cubic_error rad (mul_nonneg kp.le pos.le) (by simpa only [norm_one,mul_one] using grad 1) (by simpa only [Complex.norm_I,mul_one] using grad I) sign fx fy
  have bound:H (G z)≤(δ*R)*Real.exp ((1/2)*(z.re+1)):=ht.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg δp.le rp.le))
  have dec:=cubic_log_height_error_majorant z rp kp (mul_pos δp rp) pos.le bound
  change (K*H (G z))^3/‖Complex.exp z*(R:ℂ)‖^2 ≤ C*Real.exp ((3*(1/2)-2)*z.re) at dec
  rw [show (3*(1/2)-2)*z.re= -z.re/2 by ring] at dec
  exact ⟨pr,ag,sv,ex.trans dec,ey.trans dec⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_the_two_whole_interleaved_exterior_quadrants_of_one_actual_positive_primary_leaf_the_same_global_conjugate_height_has_true_signed_logarithmic_flux_with_exponentially_integrable_errors
