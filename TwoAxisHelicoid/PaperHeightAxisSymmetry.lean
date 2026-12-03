import TwoAxisHelicoid.PaperHeightSchwarzNormalization
import TwoAxisHelicoid.PaperTranslatedHeightInverse
import TwoAxisHelicoid.PaperVerticalAxisGaussLog

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology ComplexConjugate Manifold ContDiff

private theorem reciprocal_log_norm {a b : ℂ} (eq : a*conj b=1) :
    Real.log ‖a‖ = -Real.log ‖b‖ := by
  have n := congrArg norm eq
  rw [norm_mul,norm_conj,norm_one] at n
  have na : ‖a‖ ≠ 0 := fun h => by simp [h] at n
  have nb : ‖b‖ ≠ 0 := fun h => by simp [h] at n
  have l := congrArg Real.log n
  rw [Real.log_mul na nb,Real.log_one] at l
  linarith

private theorem measured_height_near_simple_pole {Y : ℂ → Fin 3 → ℝ} {W : ℂ→ℂ}
    (m : MeromorphicAt W 0) (o : meromorphicOrderAt W 0=(-1:ℤ)) {d : ℝ}
    (height : ∀ᶠ z in 𝓝[≠] (0:ℂ), Y z 2=(W z).re+d) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 := by
  have ord := meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) o
  have nz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero m.deriv).mp (by rw [ord]; norm_num)
  filter_upwards [nz,m.eventually_analyticAt,punctured_germ_eventually_local (show
    (fun z=>Y z 2) =ᶠ[𝓝[≠] (0:ℂ)] (fun z=>(W z).re+d) from height)] with z non an eq
  have h := ((reCLM.hasFDerivAt.comp z (an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).add_const d).congr_of_eventuallyEq eq
  have same : immersionComplexCoefficient Y z 2=deriv W z := by
    unfold immersionComplexCoefficient scalarComplexCoefficient
    rw [h.fderiv]
    change ((1*deriv W z).re:ℂ)-I*((I*deriv W z).re:ℂ)=deriv W z
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  exact same ▸ non

/-- On a bare regular minimal embedded surface with the vertical line, an
actual meromorphic complex height with a simple pole admits an imaginary
translation for which the physical Schwarz half-turn is conjugation
throughout a full exterior disk. The measured Gauss log-norm is odd there.
No curvature bound or pole condition on the Gauss map is used. -/
theorem vertical_axis_in_exterior_height_coordinate {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [PreconnectedSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e)
    (axis : ∀ r : ℝ, (![0,0,r] : Fin 3 → ℝ)∈range X)
    (E : PuncturedComplexEnd M) (hol : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {W : ℂ → ℂ} (mer : MeromorphicAt W 0) (order : meromorphicOrderAt W 0=(-1:ℤ))
    {d : ℝ} (height : ∀ᶠ z in 𝓝[≠] (0:ℂ), X (E.coord.symm z) 2=(W z).re+d) :
    let Y := X ∘ E.coord.symm
    let g := immersionGaussMap Y
    ∃ (f : M ≃ₜ M) (b : ℝ) (K : ℂ → ℂ), AntiholomorphicInSurfaceCharts f ∧ Function.Involutive f ∧
      (∀ p, X (f p)=halfTurnZ (X p)) ∧
      let H := fun z => W z-I*(b/2:ℝ)
      Tendsto H (𝓝[≠] (0:ℂ)) (cobounded ℂ) ∧ Tendsto K (cobounded ℂ) (𝓝[≠] 0) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), K (H z)=z ∧
        W (E.coord (f (E.coord.symm z)))=conj (W z)+I*b) ∧
      ∀ᶠ ξ in cobounded ℂ, H (K ξ)=ξ ∧ AnalyticAt ℂ K ξ ∧ Y (K ξ) 2=ξ.re+d ∧
        E.coord.symm (K (conj ξ))=f (E.coord.symm (K ξ)) ∧
        Y (K (conj ξ))=halfTurnZ (Y (K ξ)) ∧
        g (K (conj ξ))*conj (g (K ξ))=1 ∧
        Real.log ‖g (K (conj ξ))‖ = -Real.log ‖g (K ξ)‖ := by
  let Y := X ∘ E.coord.symm
  let g := immersionGaussMap Y
  obtain ⟨f,anti,invol,move⟩ := vertical_schwarz_on_original_surface closed charts axis
  obtain ⟨v,va,v0,vn,hit⟩ := antiholomorphic_involution_at_puncture E f invol (anti _ _ hol hol)
  have vt : Tendsto v (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
    simpa only [v0] using va.differentiableAt.hasDerivAt.tendsto_nhdsNE vn
  have ct := conjugation_tendsto_punctured_origin
  have spatial : Y ∘ v =ᶠ[𝓝[≠] (0:ℂ)] halfTurnZ ∘ Y ∘ conj :=
    hit.mono (fun z h => (congrArg X h.2).trans (move (E.coord.symm (conj z))))
  have realEq : ∀ᶠ z in 𝓝[≠] (0:ℂ), (W (v z)).re=(W (conj z)).re := by
    filter_upwards [vt.eventually height,ct.eventually height,spatial] with z a b eq
    have hz := congrFun eq 2
    change X (E.coord.symm (v z)) 2=X (E.coord.symm (conj z)) 2 at hz
    linarith
  obtain ⟨b,shift⟩ := height_schwarz_imaginary_constant mer.eventually_analyticAt va vt realEq
  let H (z : ℂ) := W z-I*(b/2:ℝ)
  obtain ⟨K,kt,ht,left,right⟩ := simple_pole_translated_exterior_inverse mer order (-(I*(b/2:ℝ)))
  have l : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (H z)=z := by simpa only [H,sub_eq_add_neg] using left
  have r : ∀ᶠ w in cobounded ℂ, H (K w)=w ∧ AnalyticAt ℂ K w := by simpa only [H,sub_eq_add_neg] using right
  have sym : ∀ᶠ z in 𝓝[≠] (0:ℂ), H (v z)=conj (H (conj z)) := by
    filter_upwards [shift] with z h
    dsimp only [H]
    rw [h,map_sub,map_mul,conj_I,conj_ofReal]
    push_cast
    ring
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have non := measured_height_near_simple_pole (Y:=Y) mer order height
  have reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ComplexNull (immersionComplexCoefficient Y z) ∧
      immersionComplexCoefficient Y z 2≠0 := by
    filter_upwards [target,non] with z mem nz
    obtain ⟨hh,cc,_⟩ := harmonic_immersion_chart_maximal charts hol z mem
    exact ⟨(analyticAt_pi_iff.mpr fun k => _root_.HarmonicAt.analyticAt (hh k)).differentiableAt,
      immersionComplexCoefficient_null cc,nz⟩
  have recip : ∀ᶠ z in 𝓝[≠] (0:ℂ),g (v z)*conj (g (conj z))=1 := by
    filter_upwards [ct.eventually reg,vt.eventually reg,va.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (va.deriv.continuousAt.eventually_ne vn).filter_mono nhdsWithin_le_nhds,
      punctured_germ_eventually_local spatial] with z a c analytic unit germ
    exact vertical_half_turn_gauss_germ a.1 c.1 analytic.differentiableAt unit a.2.1 a.2.2 germ
  have physical : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (conj (H z))=v (conj z) ∧
      E.coord.symm (v (conj z))=f (E.coord.symm z) ∧
      W (E.coord (f (E.coord.symm z)))=conj (W z)+I*b ∧ g (v (conj z))*conj (g z)=1 := by
    filter_upwards [ct.eventually hit,ct.eventually shift,ct.eventually sym,
      (vt.comp ct).eventually l,ct.eventually recip] with z point add eq k rc
    simp only [starRingEnd_self_apply] at point add eq rc
    change K (H (v (conj z)))=v (conj z) at k
    have p := (congrArg E.coord point.2).symm.trans (E.coord.right_inv point.1)
    exact ⟨eq ▸ k,point.2,(congrArg W p).trans add,rc⟩
  refine ⟨f,b,K,anti,invol,move,by simpa only [H,sub_eq_add_neg] using ht,kt,?_,?_⟩
  · filter_upwards [l,physical] with z a c using ⟨a,c.2.2.1⟩
  · filter_upwards [r,kt.eventually physical,kt.eventually height] with ξ h p val
    rw [h.1] at p
    have im : (H (K ξ)).re=(W (K ξ)).re := by simp [H]
    have hx : Y (K ξ) 2=ξ.re+d := by change X (E.coord.symm (K ξ)) 2=_; rw [val,←im,h.1]
    have point := (congrArg E.coord.symm p.1).trans p.2.1
    have gauss := (congrArg (fun y => g y*conj (g (K ξ))) p.1).trans p.2.2.2
    exact ⟨h.1,h.2,hx,point,(congrArg X point).trans (move _),gauss,reciprocal_log_norm gauss⟩

end TwoAxisHelicoid.Paper
