import TwoAxisHelicoid.EmbeddedHorizontalLevelRays
import TwoAxisHelicoid.GeometricGraphEndProposition
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

namespace TwoAxisHelicoid
open Complex Set Filter Metric Bornology Topology InnerProductSpace
open scoped Topology ContDiff Manifold

/-- A genuine single-valued holomorphic Gauss logarithm has the measured
logarithmic differential for its derivative throughout a punctured germ. -/
private theorem punctured_log_has_measured_derivative {F g : ℂ → ℂ}
    (log : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ g z=exp (F z)) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt F (logDeriv g z) z := by
  have eq : g =ᶠ[𝓝[≠] (0:ℂ)] fun z => exp (F z) := log.mono fun _ h => h.2
  filter_upwards [log,punctured_germ_eventually_local eq] with z info localForm
  have d := info.1.differentiableAt.hasDerivAt
  have prod := (Complex.hasDerivAt_exp (F z)).comp z d
  have gd : deriv g z=exp (F z)*deriv F z := localForm.deriv_eq.trans prod.deriv
  simpa only [logDeriv_apply,gd,info.2,mul_div_cancel_left₀ _ (exp_ne_zero _)] using d

/-- The two measured double poles and a single-valued Gauss logarithm
suffice for the full exterior conclusion of Proposition 2.1. The original
surface can have any genus. The sign and nonvanishing of the pitch and the
holomorphic correction are obtained in its actual height coordinate. -/
theorem embedded_double_poles_and_gauss_log_give_exterior {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (A : GeometricDoublePoleEnd X)
    {F : ℂ → ℂ} (single : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧
        immersionGaussMap (X ∘ A.endChart.coord.symm) z=exp (F z)) :
    ∃ D : GeometricExteriorCoordinate X, D.correction 0=0 ∧
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
        immersionGaussLogDerivative (X ∘ A.endChart.coord.symm) z -
          I*(D.pitch:ℂ)*immersionComplexCoefficient (X ∘ A.endChart.coord.symm) z 2 = Q z := by
  let E := A.endChart
  let Y := X ∘ E.coord.symm
  let g := immersionGaussMap Y
  let h := fun z => immersionComplexCoefficient Y z 2
  have chart := harmonic_immersion_chart_maximal charts A.holomorphic
  have harm : ∀ᶠ z in 𝓝[≠] (0:ℂ), HarmonicAt (fun w => Y w 2) z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z nz near
    exact (chart z (E.mem_target_of_ball_ne near nz)).1 2
  obtain ⟨R,Rp,trivialPeriod⟩ := physical_harmonic_end_zero_peripheral_flux charts E A.holomorphic 2
  have period (s : ℝ) (sp : 0<s) : ∃ r∈Ioo (0:ℝ) s,
      (∮ z in C(0,r), immersionComplexCoefficient Y z 2)=0 := by
    let r := min R s/2
    have small : r<min R s := half_lt_self (lt_min Rp sp)
    exact ⟨r,⟨half_pos (lt_min Rp sp),small.trans_le (min_le_right _ _)⟩,
      trivialPeriod r ⟨half_pos (lt_min Rp sp),small.trans_le (min_le_left _ _)⟩⟩
  obtain ⟨H,prim⟩ := harmonic_puncture_primitive_of_peripheral_flux harm
    (fun s sp => by
      obtain ⟨r,hr,p⟩ := period s sp
      exact ⟨r,hr,congrArg Complex.im p⟩)
  have domain : ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈E.coord.target := by
    change E.coord.target∈𝓝[≠] (0:ℂ)
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)) self_mem_nhdsWithin
  have single' : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ g z=exp (F z) := single
  obtain ⟨hm,ho⟩ := primitive_simple_pole_of_double_differential A.height A.heightOrder (prim.mono fun _ p => p.1)
  obtain ⟨fm,fo⟩ := primitive_simple_pole_of_double_differential A.gauss A.gaussOrder
    (punctured_log_has_measured_derivative single')
  have fac : ∀ᶠ z in 𝓝[≠] (0:ℂ), g z=z^(0:ℤ)*exp (F z) := by
    simpa only [zpow_zero,one_mul] using single'.mono (fun _ p => p.2)
  obtain ⟨k,B,c,ka,k0,kl,ba,bn,cn,left,right⟩ := winding_height_normal_form hm fm ho fo fac
  let K := fun w : ℂ => k w⁻¹
  have inf : Tendsto (Inv.inv : ℂ → ℂ) (cobounded ℂ) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv₀_cobounded,?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with w hw
    exact inv_ne_zero (norm_pos_iff.mp hw)
  have klim : Tendsto K (cobounded ℂ) (𝓝[≠] 0) := kl.comp inf
  have fact : ∀ᶠ w in cobounded ℂ, H (K w)=w ∧ g (K w)=exp (c*w)*B w⁻¹ := by
    filter_upwards [inf.eventually right] with w co
    simpa only [K,inv_inv,inv_zpow,zpow_neg,div_inv_eq_mul,zpow_zero,one_mul] using co
  obtain ⟨d,ρ,rp,target,tail,sub,_,fw,bw,ad,ai⟩ := punctured_height_exterior_chart ka k0 klim
    (hm.eventually_analyticAt.and left) (fact.mono fun _ p => p.1)
    (domain.and (prim.mono fun _ p => p.2)) (univ_mem (f:=cobounded ℂ))
  let e := E.coord.trans d
  have composed := E.compose_holomorphic_end_chart A.holomorphic d tail (fun _ p => (sub p).1) ad ai
  have et : e.target={w : ℂ | ρ<‖w‖} := composed.1.trans target
  have height (x : M) (hx : x∈e.source) : X x 2=(e x).re := by
    have q := (sub hx.2).2
    change (H (E.coord x)).re=X (E.coord.symm (E.coord x)) 2 at q
    change X x 2=(d (E.coord x)).re
    rw [E.coord.left_inv hx.1,← fw] at q
    exact q.symm
  have dt : d.target∈cobounded ℂ := by
    rw [target]
    exact tendsto_norm_cobounded_atTop.eventually_gt_atTop ρ
  have inverse : H ∘ K =ᶠ[cobounded ℂ] id := fact.mono fun _ p => p.1
  have same : X ∘ e.symm =ᶠ[cobounded ℂ] Y ∘ K := .of_forall (fun w => congrArg Y (bw w))
  have measured : ∀ᶠ w in cobounded ℂ, HasFDerivAt (X ∘ e.symm)
      (nullRealDerivative (weierstrassTriple (exp (c*w)*B w⁻¹) 1)) w := by
    filter_upwards [dt,klim.eventually prim,klim.eventually domain,fact,
      complex_cobounded_eventuallyEq_nhds inverse,complex_cobounded_eventuallyEq_nhds same] with w hw hp hz gval inv pos
    have y := chart (K w) hz
    have dy : DifferentiableAt ℝ Y (K w) :=
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (y.1 j)).differentiableAt
    have kA : DifferentiableAt ℂ K w := (show (d.symm : ℂ → ℂ)=K from funext bw) ▸ (ai w hw).differentiableAt
    have pair := inverse_height_pullback_weierstrass dy y.2.1 kA hp.1 inv
    exact gval.2 ▸ pair.1.congr_of_eventuallyEq pos
  have atEnd : Tendsto e.symm (cobounded ℂ) (cocompact M) := by
    apply (E.from_zero.comp klim).congr
    intro w
    change E.coord.symm (K w)=E.coord.symm (d.symm w)
    rw [bw]
  have total : Tendsto X (cocompact M) (cobounded (Fin 3 → ℝ)) := by
    rw [Metric.cobounded_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp closed.isProperMap).2
  have inject : InjOn (X ∘ e.symm) {w : ℂ | ρ<‖w‖} := by
    rw [←et]
    exact fun _ hx _ hy eq => e.symm.injOn hx hy (closed.injective eq)
  have atHeight : ∀ᶠ w in cobounded ℂ, (X ∘ e.symm) w 2=0+w.re := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ρ] with w far
    have mem : w∈e.target := et ▸ far
    change X (e.symm w) 2=0+w.re
    rw [height _ (e.map_target mem),e.right_inv mem,zero_add]
  have coeff := embedded_height_exterior_forces_imaginary_exponent inject
    (tendsto_norm_cobounded_atTop.comp (total.comp atEnd)) atHeight ba bn measured
  have imag : c=I*(c.im:ℂ) := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,coeff]
  have Hlim := tendsto_cobounded_of_meromorphicOrderAt_neg (show meromorphicOrderAt H 0<0 by
    rw [ho]; exact_mod_cast (by decide : (-1:ℤ)<0))
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), g z=exp (c*H z)*B (H z)⁻¹ := by
    filter_upwards [left,Hlim.eventually fact] with z inv gf
    change k (H z)⁻¹=z at inv
    simpa only [K,inv] using gf.2
  obtain ⟨Q,qa,logForm⟩ := logarithmic_remainder_after_winding_elimination hm ho ba bn
    (prim.mono fun _ p => p.1) eq
  obtain ⟨D,pitch,base⟩ := geometric_exterior_of_cap_differentials (α:=c.im) charts A period
    ⟨Q,qa,by rw [←imag]; exact logForm⟩
  refine ⟨D,base,Q,qa,?_⟩
  rw [pitch,←imag]
  exact logForm

end TwoAxisHelicoid
