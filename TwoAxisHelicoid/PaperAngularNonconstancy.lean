import TwoAxisHelicoid.PaperSeparatedLogGraph
import TwoAxisHelicoid.LogarithmicGraphRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Topology Filter Metric
open scoped Topology

/-- Strict angular ordering gives actual separation of each consecutive
turn, including across all changes of argument. -/
theorem angular_order_gives_turn_order {u : ℂ → ℝ} {a : ℝ}
    (h : (∀ x:ℝ,a<x → StrictMono (fun t:ℝ => u ⟨x,t⟩)) ∨
      (∀ x:ℝ,a<x → StrictAnti (fun t:ℝ => u ⟨x,t⟩))) :
    (∀ z:ℂ,a<z.re → u z<u (z+logarithmicGraphStep)) ∨
      (∀ z:ℂ,a<z.re → u (z+logarithmicGraphStep)<u z) := by
  have shift (z:ℂ) : z+logarithmicGraphStep=⟨z.re,z.im+2*Real.pi⟩ := by
    apply Complex.ext <;> simp [logarithmicGraphStep,mul_re,mul_im]
  have lt (z:ℂ) : z.im<z.im+2*Real.pi := by linarith [Real.pi_pos]
  rcases h with inc|dec
  · exact Or.inl (fun z hz => shift z ▸ inc _ hz (lt z))
  · exact Or.inr (fun z hz => shift z ▸ dec _ hz (lt z))

/-- Injectivity of the real part along the angular line through a
point excludes local constancy of the physical complex measurement. -/
theorem not_locally_constant_of_angular_injection {W : ℂ → ℂ} {z : ℂ}
    (inj : Injective (fun t:ℝ => (W ⟨z.re,t⟩).re)) :
    ¬(W =ᶠ[𝓝 z] fun _ => W z) := by
  intro eq
  let e := fun t:ℝ => Complex.equivRealProdCLM.symm (z.re,t)
  have ce : Continuous e := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id)
  have toz : Tendsto e (𝓝 z.im) (𝓝 z) := ce.continuousAt
  have near : ∀ᶠ t in 𝓝 z.im, t=z.im := (toz.eventually eq).mono fun t ht =>
    inj (congrArg Complex.re ht)
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp near
  have inside : z.im+r/2∈ball z.im r := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos rp)]
    linarith
  have falseEq : z.im+r/2=z.im := small inside
  linarith

end TwoAxisHelicoid.Paper
