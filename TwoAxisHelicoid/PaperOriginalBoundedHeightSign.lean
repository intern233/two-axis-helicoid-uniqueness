import TwoAxisHelicoid.PaperWeakReflectedLogPole
import TwoAxisHelicoid.PaperReciprocalHeightParameter
import TwoAxisHelicoid.PaperSignedLogPole

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bornology
open scoped Topology ComplexConjugate

/-- Analytic transfer from a geometric sign in the original puncture chart
to the exact order there. The real-part sign is specified in the normalized
height plane, while the logarithmic differential in the conclusion is in
the original coordinate. -/
theorem original_gauss_log_order_of_bounded_height_side {Y : ℂ → Fin 3 → ℝ} {W K : ℂ → ℂ}
    (m : MeromorphicAt W 0) (o : meromorphicOrderAt W 0=(-1:ℤ)) (c : ℂ)
    (left : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (W z+c)=z)
    (right : ∀ᶠ ξ in cobounded ℂ, W (K ξ)+c=ξ)
    (reflected : ∀ᶠ ξ in cobounded ℂ, Real.log ‖immersionGaussMap Y (K (conj ξ))‖=
      -Real.log ‖immersionGaussMap Y (K ξ)‖)
    (logarithm : ∃ F : ℂ→ℂ, ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ immersionGaussMap Y z=exp (F z))
    (unbounded : ∀ A : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), A<‖immersionGaussMap Y z‖)
    {s B : ℝ} (sn : s≠0) (bp : 0≤B) (sign : ∀ᶠ z in 𝓝[≠] (0:ℂ), 0<(W z+c).im → -B≤s*Real.log ‖immersionGaussMap Y z‖) :
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=(-2:ℤ) := by
  obtain ⟨q,k,aq,q0,qn,ak,k0,kn,kq,_,_,same⟩ := reciprocal_height_inverse_germs m o c left
  obtain ⟨F,lg⟩ := logarithm
  let G := F ∘ k
  let g := immersionGaussMap Y
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by simpa only [k0] using ak.differentiableAt.hasDerivAt.tendsto_nhdsNE kn
  have qt : Tendsto q (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by simpa only [q0] using aq.differentiableAt.hasDerivAt.tendsto_nhdsNE qn
  have inv := tendsto_inv₀_nhdsNE_zero (α:=ℂ)
  have cc := conjugation_tendsto_punctured_origin
  have logRe : ∀ᶠ z in 𝓝[≠] (0:ℂ), Real.log ‖g z‖=(F z).re := lg.mono fun z hz => by
    change Real.log ‖immersionGaussMap Y z‖=(F z).re
    rw [hz.2,norm_exp,Real.log_exp]
  have hk : ∀ᶠ z in 𝓝[≠] (0:ℂ), W (k z)+c=z⁻¹ := by
    filter_upwards [same,inv.eventually right] with z e f
    rwa [e]
  have odd : ∀ᶠ z in 𝓝[≠] (0:ℂ), (G (conj z)).re= -(G z).re := by
    filter_upwards [same,cc.eventually same,kt.eventually logRe,(kt.comp cc).eventually logRe,inv.eventually reflected] with z ks cs vl vc sym
    change (F (k (conj z))).re= -(F (k z)).re
    change Real.log ‖g (k (conj z))‖=(F (k (conj z))).re at vc
    rw [←vc,←vl,ks,cs]
    simpa only [map_inv₀] using sym
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ G z ∧ (G (conj z)).re= -(G z).re ∧
      (0<z.im → -B≤(-s)*(G z).re) := by
    filter_upwards [kt.eventually lg,ak.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,odd,
      (kt.comp cc).eventually sign,cc.eventually hk,(kt.comp cc).eventually logRe] with z hol loc oddz side h real
    refine ⟨hol.1.differentiableAt.comp z loc.differentiableAt,oddz,?_⟩
    intro pos
    have zp : z≠0 := fun eq => by simp [eq] at pos
    have pos' : 0<((conj z)⁻¹).im := by
      rw [inv_im,conj_im,neg_neg]
      exact div_pos pos (normSq_pos.mpr (fun h => zp (Complex.conjCLE.injective (h.trans (map_zero conj).symm))))
    have b := side (h ▸ pos')
    rw [real] at b
    change -B≤s*(G (conj z)).re at b
    rw [oddz] at b
    linarith
  obtain ⟨r,rp,ball⟩ := Metric.mem_nhdsWithin_iff.mp data
  have atZ (z : ℂ) (p : 0<‖z‖) (sm : ‖z‖<r) :=
    ball (show z∈Metric.ball (0:ℂ) r ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr sm,norm_pos_iff.mp p⟩)
  have high (A : ℝ) : ∃ᶠ z in 𝓝[≠] (0:ℂ), A<(G z).re := by
    intro bound
    have e := qt.eventually bound
    obtain ⟨z,⟨⟨sz,l⟩,vk⟩,neg⟩ := (((unbounded (Real.exp A)).and_eventually lg).and_eventually
      (kq.filter_mono nhdsWithin_le_nhds)).and_eventually e |>.exists
    apply neg
    change A<(F (k (q z))).re
    rw [vk]
    exact Real.exp_lt_exp.mp (by simpa only [l.2,norm_exp] using sz)
  obtain ⟨mg,og,_,_⟩ := log_simple_pole_of_bounded_wrong_side rp (neg_ne_zero.mpr sn) bp
    (fun z p sm => (atZ z p sm).1) (fun z p sm => (atZ z p sm).2.1)
    (fun z p sm => (atZ z p sm).2.2) high
  have pull : F =ᶠ[𝓝[≠] (0:ℂ)] G ∘ q :=
    (kq.filter_mono nhdsWithin_le_nhds).mono fun z hz => (congrArg F hz).symm
  have mf : MeromorphicAt F 0 := ((show MeromorphicAt G (q 0) by rw [q0]; exact mg).comp_analyticAt aq).congr pull.symm
  have of' : meromorphicOrderAt F 0=(-1:ℤ) := by
    rw [meromorphicOrderAt_congr pull,meromorphicOrderAt_comp_of_deriv_ne_zero aq qn,q0,og]
  have ord := meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) of'
  have eq : immersionGaussLogDerivative Y =ᶠ[𝓝[≠] (0:ℂ)] deriv F := by
    have localGauss : immersionGaussMap Y =ᶠ[𝓝[≠] (0:ℂ)] fun z=>exp (F z) := lg.mono fun _ h => h.2
    filter_upwards [punctured_germ_eventually_local localGauss,lg] with z ga h
    rw [immersionGaussLogDerivative,ga.deriv_eq,h.1.differentiableAt.hasDerivAt.cexp.deriv,h.2]
    field_simp
  exact ⟨mf.deriv.congr eq.symm,(meromorphicOrderAt_congr eq).trans (by simpa using ord)⟩

end TwoAxisHelicoid.Paper
