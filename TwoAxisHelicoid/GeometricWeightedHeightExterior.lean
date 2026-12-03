import TwoAxisHelicoid.PhysicalGraphHolomorphicRemainder
import TwoAxisHelicoid.PhysicalEndPeripheralResidue
import TwoAxisHelicoid.EmbeddedLogarithmicPoleEnd

namespace TwoAxisHelicoid
open Complex Set Filter Metric Bornology Topology InnerProductSpace
open scoped Topology ContDiff Manifold

/-- Normal form before the winding has been eliminated. The coordinate
belongs to the original complex atlas, is a true height coordinate, and
records both the measured Gauss map and the complete spatial derivative. -/
structure WindingExteriorCoordinate {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (X : M → Fin 3 → ℝ) where
  chart : OpenPartialHomeomorph M ℂ
  radius : ℝ
  radius_pos : 0<radius
  target : chart.target={w : ℂ | radius<‖w‖}
  compact_core : IsCompact chart.sourceᶜ
  holomorphic : chart∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M
  height : ∀ x∈chart.source, X x 2=(chart x).re
  end_limit : Tendsto chart.symm (cobounded ℂ) (cocompact M)
  winding : ℤ
  exponent : ℂ
  exponent_ne : exponent≠0
  unit : ℂ → ℂ
  analytic : AnalyticAt ℂ unit 0
  unit_ne : unit 0≠0
  measured : ∀ᶠ w in cobounded ℂ, let g := w^winding*exp (exponent*w)*unit w⁻¹
    immersionGaussMap (X ∘ chart.symm) w=g ∧
      HasFDerivAt (X ∘ chart.symm) (nullRealDerivative (weierstrassTriple g 1)) w

/-- For arbitrary genus, the two measured pole orders give an actual
exterior coordinate without any assumption on the logarithmic Gauss
period. Vanishing of the integer in that coordinate suffices for the
normalized end differential in the original puncture chart. -/
theorem measured_double_poles_have_winding_exterior {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (A : GeometricDoublePoleEnd X) :
    ∃ D : WindingExteriorCoordinate X, D.winding=0 →
      ∃ G : GeometricExteriorCoordinate X, G.correction 0=0 ∧
        ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
          immersionGaussLogDerivative (X ∘ A.endChart.coord.symm) z-
            I*(G.pitch:ℂ)*immersionComplexCoefficient (X ∘ A.endChart.coord.symm) z 2=Q z := by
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
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), h z≠0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero A.height).mp (by rw [A.heightOrder]; decide)
  have reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0 := by
    filter_upwards [domain,hn] with z hz non
    have c := chart z hz
    have an (j : Fin 3) : AnalyticAt ℂ (fun w => immersionComplexCoefficient Y w j) z :=
      scalarComplexCoefficient_analyticAt (c.1 j)
    have null := immersionComplexCoefficient_null c.2.1
    exact ⟨nullGauss_analyticAt_of_height an null non,nullGauss_ne_zero_of_height null non⟩
  obtain ⟨hm,ho,n,F,fm,fo,fac⟩ := logarithmic_factors_of_measured_double_poles (g:=g)
    A.height A.heightOrder A.gauss A.gaussOrder reg (prim.mono fun _ p => p.1)
  obtain ⟨k,B,c,ka,k0,kl,ba,bn,cn,left,right⟩ := winding_height_normal_form hm fm ho fo fac
  let K := fun w : ℂ => k w⁻¹
  have inf : Tendsto (Inv.inv : ℂ → ℂ) (cobounded ℂ) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv₀_cobounded,?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with w hw
    exact inv_ne_zero (norm_pos_iff.mp hw)
  have klim : Tendsto K (cobounded ℂ) (𝓝[≠] 0) := kl.comp inf
  have fact : ∀ᶠ w in cobounded ℂ, H (K w)=w ∧ g (K w)=w^(-n)*exp (c*w)*B w⁻¹ := by
    filter_upwards [inf.eventually right] with w co
    simpa only [K,inv_inv,inv_zpow,zpow_neg,div_inv_eq_mul] using co
  obtain ⟨d,R,rp,target,tail,sub,_,fw,bw,ad,ai⟩ := punctured_height_exterior_chart ka k0 klim
    (hm.eventually_analyticAt.and left) (fact.mono fun _ p => p.1)
    (domain.and (prim.mono fun _ p => p.2)) (univ_mem (f:=cobounded ℂ))
  let e := E.coord.trans d
  have composed := E.compose_holomorphic_end_chart A.holomorphic d tail (fun _ p => (sub p).1) ad ai
  have et : e.target={w : ℂ | R<‖w‖} := composed.1.trans target
  have height (x : M) (hx : x∈e.source) : X x 2=(e x).re := by
    have q := (sub hx.2).2
    change (H (E.coord x)).re=X (E.coord.symm (E.coord x)) 2 at q
    change X x 2=(d (E.coord x)).re
    rw [E.coord.left_inv hx.1,← fw] at q
    exact q.symm
  have dt : d.target∈cobounded ℂ := by
    rw [target]
    exact tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  have inverse : H ∘ K =ᶠ[cobounded ℂ] id := fact.mono fun _ p => p.1
  have same : X ∘ e.symm =ᶠ[cobounded ℂ] Y ∘ K := .of_forall (fun w => congrArg Y (bw w))
  have measured : ∀ᶠ w in cobounded ℂ, immersionGaussMap (X ∘ e.symm) w=w^(-n)*exp (c*w)*B w⁻¹ ∧
      HasFDerivAt (X ∘ e.symm) (nullRealDerivative (weierstrassTriple (w^(-n)*exp (c*w)*B w⁻¹) 1)) w := by
    filter_upwards [dt,klim.eventually prim,klim.eventually domain,fact,
      complex_cobounded_eventuallyEq_nhds inverse,complex_cobounded_eventuallyEq_nhds same] with w hw hp hz gval inv pos
    have y := chart (K w) hz
    have dy : DifferentiableAt ℝ Y (K w) :=
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (y.1 j)).differentiableAt
    have kA : DifferentiableAt ℂ K w := (show (d.symm : ℂ → ℂ)=K from funext bw) ▸ (ai w hw).differentiableAt
    have pair := inverse_height_pullback_weierstrass dy y.2.1 kA hp.1 inv
    have equal : immersionComplexCoefficient (X ∘ e.symm) w=immersionComplexCoefficient (Y ∘ K) w := by
      funext j
      unfold immersionComplexCoefficient scalarComplexCoefficient
      have eq : (fun v => (X ∘ e.symm) v j)=ᶠ[𝓝 w] fun v => (Y ∘ K) v j := pos.fun_comp (fun r => r j)
      rw [eq.fderiv_eq (𝕜:=ℝ)]
    exact ⟨(congrArg nullGauss equal).trans (pair.2.trans gval.2),gval.2 ▸ pair.1.congr_of_eventuallyEq pos⟩
  have atEnd : Tendsto e.symm (cobounded ℂ) (cocompact M) := by
    apply (E.from_zero.comp klim).congr
    intro w
    change E.coord.symm (K w)=E.coord.symm (d.symm w)
    rw [bw]
  refine ⟨⟨e,R,rp,et,composed.2.1,composed.2.2,height,atEnd,-n,c,cn,B,ba,bn,measured⟩,?_⟩
  intro vanish
  change -n=0 at vanish
  have zero := neg_eq_zero.mp vanish
  apply embedded_double_poles_and_gauss_log_give_exterior X closed charts A (F:=F)
  filter_upwards [fm.eventually_analyticAt,fac] with z analytic data
  exact ⟨analytic,by simpa only [zero,zpow_zero,one_mul] using data⟩

end TwoAxisHelicoid
