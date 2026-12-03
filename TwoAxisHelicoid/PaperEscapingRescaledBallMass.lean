import TwoAxisHelicoid.PaperPositiveMassForcesRadialTangency

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Function Metric Topology MeasureTheory
open scoped ENNReal Topology

/-- Uniform normalized mass and a positive normalized density on
shrinking-scale balls around a fixed nonzero point force infinite
total weighted measure on the original space. -/
theorem no_finite_energy_on_rescaled_positive_ball {M E:Type*}
    [MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ:Measure M) (X:M→E) (mx:Measurable X) (W:M→ℝ) {k:Filter ℕ} [k.NeBot]
    {a:ℕ→ℝ} (pos:∀ j,0<a j) (shrinks:Tendsto a k (𝓝 0)) {x:E} (nz:x≠0)
    {r b:ℝ} (rp:0<r) (bp:0<b)
    (density:∀ᶠ j in k,∀ p:M,dist (a j • X p) x<r→b*(a j)^2≤W p)
    (mass:∀ δ:ℝ,0<δ→∃ m:ℝ≥0∞,0 < m ∧ ∀ᶠ j in k,m≤(ENNReal.ofReal (a j))^2*μ ((fun p=>a j • X p) ⁻¹' ball x δ))
    (finite:μ.withDensity (fun p=>ENNReal.ofReal (W p)) univ<⊤):False := by
  let d:=‖x‖/2
  have dp:0<d:=half_pos (norm_pos_iff.mpr nz)
  let δ:=min r d
  have ep:0<δ:=lt_min rp dp
  let V:=fun j:ℕ=>(fun p=>a j • X p) ⁻¹' ball x δ
  have mv(j:ℕ):MeasurableSet (V j):=(mx.const_smul (a j)) isOpen_ball.measurableSet
  obtain ⟨m,mp,area⟩:=mass δ ep
  have esc:Tendsto (fun j=>1/a j) k atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro t
    let b':=max t 1
    have bp':0<b':=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [shrinks.eventually_lt_const (one_div_pos.mpr bp')] with j hj
    exact (le_max_left _ _).trans ((le_div_iff₀ (pos j)).mpr (by linarith only [(lt_div_iff₀ bp').mp hj]))
  refine no_positive_mass_with_escaping_tilt μ (fun p=>ENNReal.ofReal (W p)) X mx finite V mv
    (a:=a) dp bp mp esc ?_ area ?_
  · apply Eventually.of_forall
    intro j p hp
    have near:dist x (a j • X p)<δ:=(dist_comm _ _).trans_lt (mem_ball.mp hp)
    have h:=norm_sub_norm_le x (a j • X p)
    rw [←dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (pos j)] at h
    rw [mul_one_div]
    apply (div_le_iff₀ (pos j)).mpr
    dsimp [δ,d] at near ⊢
    nlinarith only [h,near,min_le_right r (‖x‖/2)]
  · filter_upwards [density] with j hj
    intro p hp
    have q:=hj p ((mem_ball.mp hp).trans_le (min_le_left _ _))
    rw [←ENNReal.ofReal_pow (pos j).le,←ENNReal.ofReal_mul bp.le]
    exact ENNReal.ofReal_le_ofReal q

end TwoAxisHelicoid.Paper
