import TwoAxisHelicoid.PaperEveryActualSmallSlopeCartesianMinimalGraphHasALocalDominantHorizontalCoordinateAndItsGenuineGaussMapIsHolomorphicInThatSameCoordinate
import Mathlib.Analysis.Complex.Liouville
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ComplexConjugate ContDiff
/-- Cauchy's estimate is applied on the actual finite Gauss disk of the
original graph. The estimate retains the physical slope supremum, which is
essential after rescaling by a vanishing normal. -/
theorem on_a_cartesian_minimal_graph_disk_the_actual_stereographic_normal_has_a_complex_differential_factor_for_its_dominant_horizontal_form_bounded_by_the_slope_supremum_over_radius
    (u:ℂ→ℝ){a:ℂ}{R M:ℝ}(rp:0<R)(mp:M≤1/3)
    (smooth:∀z∈ball a R,ContDiffAt ℝ ∞ u z)(minimal:∀z∈ball a R,MinimalGraphEquation u z)
    (slopes:∀z∈ball a R,‖utsMgGrad u z‖≤M):
    let G:=fun z=>conj (utsMgGauss (utsMgGrad u z))
    ∃c₀:ℂ,‖c₀‖≤256*M/R ∧ DifferentiableAt ℝ G a ∧
      ∀v:ℂ,fderiv ℝ G a v=dominantHorizontalGraphForm (utsMgGrad u a) v*c₀:=by
  intro G
  have small:=fun z hz=>(slopes z hz).trans mp
  obtain ⟨W,A,w0,ana,germs⟩:=every_actual_small_slope_minimal_graph_has_a_dominant_horizontal_coordinate_and_a_holomorphic_gauss_germ_in_that_same_coordinate rp smooth minimal small
  have az:AnalyticAt ℂ A (W a):=w0 ▸ ana
  have germs':G=ᶠ[𝓝 a]A ∘ W:=germs.mono (fun z hz=>hz.2.2)
  let c₀:=deriv A (W a)
  have hG:=((az.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp a germs.self_of_nhds.2.1).congr_of_eventuallyEq germs'
  have lin(v:ℂ):fderiv ℝ G a v=dominantHorizontalGraphForm (utsMgGrad u a) v*c₀:=by rw [hG.fderiv];rfl
  obtain ⟨φ,g,base,hol,data⟩:=minimal_graph_actual_conformal_disk rp smooth minimal
  have rad:0<R/64:=by positivity
  have at0:(0:ℂ)∈ball 0 (R/64):=mem_ball_self rad
  have facets(w:ℂ)(hw:w∈ball 0 (R/64)):
      g w=utsMgGauss (utsMgGrad u (φ w)) ∧
      ∀v:ℂ,dominantHorizontalGraphForm (utsMgGrad u (φ w)) (fderiv ℝ φ w v)=conj v/2:=by
    obtain ⟨into,bound,sm,d⟩:=data w hw
    have full:=ball_subset_ball (show R/2≤R by linarith only [rp]) into
    exact the_actual_dominant_horizontal_form_on_a_developed_graph_of_small_slope_is_conjugation_over_two
      ((smooth _ full).differentiableAt (by simp)) (sm.differentiableAt (by simp)) d bound (small _ full)
  have mg(w:ℂ)(hw:w∈ball 0 (R/64)):‖g w‖≤M:=by
    have h:=uts_mg_gauss_lipschitz (utsMgGrad u (φ w)) 0
    simp only [show utsMgGauss 0=0 by simp [utsMgGauss],sub_zero] at h
    rw [(facets w hw).1]
    exact h.trans (slopes _ (ball_subset_ball (show R/2≤R by linarith only [rp]) (data w hw).1))
  have radius:closedBall (0:ℂ) (R/128)⊆ball 0 (R/64):=closedBall_subset_ball (by linarith only [rp])
  have cauchy:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0<R/128 by positivity)
    (f:=g) (c:=0) (hol.differentiableOn.diffContOnCl_ball radius) (fun w hw=>mg w (radius (sphere_subset_closedBall hw)))
  have agree:G∘φ=ᶠ[𝓝 0]conjCLE ∘ g:=by
    filter_upwards [ball_mem_nhds (0:ℂ) rad] with w hw
    exact congrArg conj (facets w hw).1.symm
  have dφ:=(data 0 at0).2.2.1.differentiableAt (by simp)
  have da:DifferentiableAt ℝ G (φ 0):=base ▸ hG.differentiableAt
  have c₁:=da.hasFDerivAt.comp 0 dφ.hasFDerivAt
  have c₂:=conjCLE.hasFDerivAt.comp 0 (((hol 0 at0).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ)
  have compare:=congrArg (fun l:ℂ→L[ℝ]ℂ=>l 1) (c₁.unique (c₂.congr_of_eventuallyEq agree))
  change fderiv ℝ G (φ 0) (fderiv ℝ φ 0 1)=conj (1*deriv g 0) at compare
  rw [base,lin,←base,(facets 0 at0).2 1,one_mul,map_one] at compare
  have norms:=congrArg norm compare
  simp only [norm_mul,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_conj] at norms
  refine ⟨c₀,?_,hG.differentiableAt,lin⟩
  rw [div_div_eq_mul_div] at cauchy
  convert (mul_le_mul_of_nonneg_left cauchy (by norm_num : (0:ℝ)≤2)) using 1 <;> first | linarith only [norms] | ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_cartesian_minimal_graph_disk_the_actual_stereographic_normal_has_a_complex_differential_factor_for_its_dominant_horizontal_form_bounded_by_the_slope_supremum_over_radius
