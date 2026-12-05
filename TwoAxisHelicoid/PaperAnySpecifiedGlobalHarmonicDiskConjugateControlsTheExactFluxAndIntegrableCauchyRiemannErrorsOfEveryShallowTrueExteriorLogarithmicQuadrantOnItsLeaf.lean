import TwoAxisHelicoid.PaperEachNonflatPrimaryLeafHasOnePhysicalConjugateHeightWhoseSignedGraphFluxEquationsHoldOnEveryConnectedTrueLogarithmicSheet
import TwoAxisHelicoid.PaperGraphFluxCubicError
import TwoAxisHelicoid.PaperLogFluxErrorDecay
import Mathlib.Analysis.Complex.Convex
set_option maxHeartbeats 1100000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (H x) →
    ∀(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) →
    range (fun w:complexUnitDisk=>Z (w:ℂ))=D.atlas.leaf x →
    (∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) →
    AnalyticOnNhd ℂ F complexUnitDisk → (∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w)) →
    ∀{R δ k:ℝ},B<R → 0<δ → δ≤d → k≠0 → ∀G:C(ℂ,E3),(∀z,G z∈D.atlas.leaf x) →
    (∀z:ℂ,0<z.re → 0<z.im/k → P (G z)=Complex.exp z*(R:ℂ) ∧ 0<H (G z) ∧ H (G z)<δ*R*Real.exp (z.re/2)) →
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z:ℂ,0<z.re → 0<z.im/k →
      let h:=H ∘ G
      let v:=φ ∘ G
      let W:=Real.sqrt (1+((fderiv ℝ h z 1)^2+(fderiv ℝ h z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
      AnalyticAt ℝ (G:ℂ→E3) z ∧ ContDiffAt ℝ ∞ v z ∧
      W*fderiv ℝ v z 1= -σ*fderiv ℝ h z I ∧ W*fderiv ℝ v z I=σ*fderiv ℝ h z 1 ∧
      (∀b:ℂ,|fderiv ℝ h z b|≤K*h z*‖b‖) ∧
      |σ*fderiv ℝ v z 1+fderiv ℝ h z I| ≤ ((K*(δ*R))^3*Real.exp (3*(1/2))/R^2)*Real.exp (-z.re/2) ∧
      |σ*fderiv ℝ v z I-fderiv ℝ h z 1| ≤ ((K*(δ*R))^3*Real.exp (3*(1/2))/R^2)*Real.exp (-z.re/2) :=by
  intro P H
  obtain ⟨B,bp,d,dp,K,kp,smooth⟩:=every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height D flat normal
  refine ⟨B,bp,d,dp,K,kp,?_⟩
  intro x xr nf Z F φ emb ran geo an rep R δ k rb δp dd kn G member bounds
  have rp:=bp.trans rb
  let C:=(K*(δ*R))^3*Real.exp (3*(1/2))/R^2
  let U:Set ℂ:={z|0<z.re ∧ 0<z.im/k}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k))
  have con:IsPreconnected U:=by
    rcases lt_or_gt_of_ne kn with neg|pos
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|z.im<0}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff,not_lt_of_ge neg.le,neg,and_false,false_or,and_true,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|0<z.im}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff_of_pos_right pos,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have forms(z:ℂ)(zu:z∈U):P (G z)=Complex.exp z*(R:ℂ) ∧ 0<H (G z) ∧ H (G z)<δ*R*Real.exp (z.re/2):=bounds _ zu.1 zu.2
  have field(z:ℂ)(zu:z∈U):AnalyticAt ℝ (G:ℂ→E3) z ∧ ∀v:ℂ,|fderiv ℝ (H ∘ G) z v| ≤ K*H (G z)*‖v‖:=by
    obtain ⟨py,hp,ht⟩:=forms z zu
    have nr:‖P (G z)‖=Real.exp z.re*R:=by rw [py,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
    have wide:R≤‖G z‖:=by
      calc
        R ≤ Real.exp z.re*R:=le_mul_of_one_le_left rp.le (Real.one_le_exp_iff.mpr zu.1.le)
        _ ≤ _:=by rw [←nr];exact (concentrationPlaneProjection_properties flat.1).2.2.1 _
    have light:H (G z)<d*‖G z‖:=ht.trans_le (by
      calc
        δ*R*Real.exp (z.re/2) ≤ d*R*Real.exp z.re:=mul_le_mul (mul_le_mul_of_nonneg_right dd rp.le) (Real.exp_le_exp.mpr (half_le_self zu.1.le)) (Real.exp_pos _).le (mul_nonneg dp.le rp.le)
        _ = d*‖P (G z)‖:=by rw [nr];ring
        _ ≤ _:=mul_le_mul_of_nonneg_left ((concentrationPlaneProjection_properties flat.1).2.2.1 _) dp.le)
    have near:∀ᶠ t in 𝓝 z,P (G t)=Complex.exp t*(R:ℂ):=by filter_upwards [op.mem_nhds zu] with t ht;exact (forms t ht).1
    obtain ⟨ag,_,_,grad⟩:=smooth x xr nf G member _ (Complex.ofReal_ne_zero.mpr rp.ne') z (rb.trans_le wide) ⟨hp,light⟩ near
    exact ⟨ag,grad⟩
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  obtain ⟨σ,sign,flux⟩:=connected_realized_log_sheet_flux n flat.1 G Z F φ R 0 rp emb geo an
    (fun w hw=>by simpa only [add_zero,show H (Z w)=inner ℝ (Z w) n from real_inner_comm (Z w) n] using rep w hw)
    G.continuous (fun z=>ran ▸ member z) (H ∘ G) U op con
    (fun z hz=>⟨(field z hz).1.contDiffAt,((H.analyticAt _).comp (field z hz).1).contDiffAt⟩) (by
      intro z hz
      have e:=(dec (G z)).symm
      rw [show concentrationPlaneProjection flat.1 (G z)=_ from (forms z hz).1] at e
      change G z=concentrationPlaneInclusion flat.1 (Complex.exp z*(R:ℂ))+H (G z) • n
      rwa [show H (G z)=inner ℝ (G z) n from real_inner_comm (G z) n])
  refine ⟨σ,sign,?_⟩
  intro z zx zy h v W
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
  exact ⟨ag,sv,fx,fy,grad,ex.trans dec,ey.trans dec⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors
