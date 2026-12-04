import TwoAxisHelicoid.PaperOriginalAxisEmbeddedConformalDisk
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm
import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.SmoothImmersionLeftInverse

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The conjugate of physical height on an actual conformal harmonic
disk differentiates to its signed conormal flux. Its derivative is
bounded by physical speed, and vanishes along the height axis. -/
theorem conformal_disk_height_conjugate_is_physical_flux
    (Z:ℂ→E3)(m:E3)(unit:‖m‖=1)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)):
    ∃F:ℂ→ℂ,AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m) ∧
      ∀z∈complexUnitDisk,∀v:ℂ,
        fderiv ℝ (Complex.imCLM ∘ F) z v= -inner ℝ (fderiv ℝ Z z (I*v)) m ∧
        |fderiv ℝ (Complex.imCLM ∘ F) z v|≤‖fderiv ℝ Z z v‖ ∧
        (∀c:ℝ,fderiv ℝ Z z v=c • m→fderiv ℝ (Complex.imCLM ∘ F) z v=0):=by
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have harm:HarmonicOnNhd (T ∘ Z) (ball (0:ℂ) 1):=fun z hz=>(geo z hz).1.comp_CLM T
  obtain ⟨F,an,rep⟩:=harm.exists_analyticOnNhd_ball_re_eq
  refine ⟨F,an,fun z hz=>(rep hz).trans (act _),?_⟩
  intro z hz v
  let B:=fderiv ℝ Z z
  let D:=fderiv ℂ F z
  let E:=D.restrictScalars ℝ
  have dF:HasFDerivAt F E z:=(an z hz).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have realpart:(Complex.reCLM ∘ F)=ᶠ[𝓝 z] T ∘ Z:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using rep hw
  have dZ:HasFDerivAt Z B z:=(geo z hz).1.1.differentiableAt (by simp) |>.hasFDerivAt
  have dre:(Complex.reCLM.comp E)=T.comp B:=((Complex.reCLM.hasFDerivAt.comp z dF).congr_of_eventuallyEq
    realpart.symm).unique (T.hasFDerivAt.comp z dZ)
  have key:fderiv ℝ (Complex.imCLM ∘ F) z v= -inner ℝ (B (I*v)) m:=by
    have eq:=congrArg (fun A:ℂ→L[ℝ]ℝ=>A (I*v)) dre
    change (E (I*v)).re=T (B (I*v)) at eq
    have mul:E (I*v)=I*E v:=D.map_smul I v
    rw [mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,act] at eq
    rw [(Complex.imCLM.hasFDerivAt.comp z dF).fderiv]
    change (E v).im=_
    linarith
  have norms(w:ℂ):‖B w‖=‖B 1‖*‖w‖:=complex_linear_parameter_conformal_speed B (geo z hz).2.1 (geo z hz).2.2 w
  have rot:‖B (I*v)‖=‖B v‖:=by rw [norms,norms v,norm_mul,Complex.norm_I,one_mul]
  have bound:|fderiv ℝ (Complex.imCLM ∘ F) z v|≤‖B v‖:=by
    rw [key,abs_neg,←rot]
    simpa only [unit,mul_one] using abs_real_inner_le_norm (B (I*v)) m
  refine ⟨key,bound,?_⟩
  intro c axis
  by_cases cz:c=0
  · rw [cz,zero_smul] at axis
    rw [axis,norm_zero] at bound
    exact abs_nonpos_iff.mp bound
  · have per:inner ℝ (B (I*v)) (B v)=0:=by
      rw [conformal_linear_inner B (geo z hz).2.1 (geo z hz).2.2]
      have p:inner ℝ (I*v) v=0:=by simp [Complex.mul_re,Complex.mul_im];ring
      rw [p,mul_zero]
    rw [axis,real_inner_smul_right] at per
    rw [key,(mul_eq_zero.mp per).resolve_left cz,neg_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_disk_height_conjugate_is_physical_flux
