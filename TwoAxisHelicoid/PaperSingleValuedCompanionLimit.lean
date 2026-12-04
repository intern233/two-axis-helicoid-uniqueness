import TwoAxisHelicoid.PaperConnectedCompanionUltralimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
variable {ι M P E : Type*} [MetricSpace P] [NormedAddCommGroup E] [ProperSpace E]
    (l : Ultrafilter ι) (X : ι → M → P) (W : ι → M → E) (U : Set P) (p : U)

/-- A single globally normalized limit works for every choice of physical
seeds approaching any point. Its restriction near every point is Lipschitz. -/
theorem single_valued_companion_on_connected_limit (pre : IsPreconnected U)
    (seeds : ∀ y : U, ∃ γ : ι → M, Tendsto (fun j => X j (γ j)) (l : Filter ι) (𝓝 (y:P)))
    (law : ∀ y : U, ∃ r > 0, ∀ᶠ j in (l : Filter ι), ∀ u v,
      dist (X j u) (y:P) < r → dist (X j v) (y:P) < r →
      dist (W j u) (W j v) ≤ 2 * dist (X j u) (X j v)) :
    ∃ (b : ι → M) (F : U → E), Tendsto (fun j => X j (b j)) (l:Filter ι) (𝓝 (p:P)) ∧ F p = 0 ∧
      (∀ y : U, ∀ γ : ι → M, Tendsto (fun j => X j (γ j)) (l : Filter ι) (𝓝 (y:P)) →
        Tendsto (fun j => W j (γ j) - W j (b j)) (l : Filter ι) (𝓝 (F y))) ∧
      (∀ y : U, ∃ r > 0, ∀ a b : U, dist (a:P) y < r → dist (b:P) y < r →
        dist (F a) (F b) ≤ 2 * dist (a:P) b) ∧ Continuous F := by
  let _ := isPreconnected_iff_preconnectedSpace.mp pre
  choose σ lim using seeds
  have bound (y : U) : ∀ᶠ z : U in 𝓝 y, ∃ C : ℝ, ∀ᶠ j in (l : Filter ι),
      dist (W j (σ z j)) (W j (σ y j)) ≤ C := by
    obtain ⟨r,rp,control⟩ := law y
    filter_upwards [continuous_subtype_val.continuousAt (ball_mem_nhds (y:P) rp)] with z zr
    refine ⟨4*r,?_⟩
    filter_upwards [control, (lim z) (isOpen_ball.mem_nhds zr), (lim y) (ball_mem_nhds (y:P) rp)] with j h za ya
    have t := dist_triangle (X j (σ z j)) y (X j (σ y j))
    rw [dist_comm (y:P) _] at t
    exact (h _ _ za ya).trans (by linarith only [t,mem_ball.mp za,mem_ball.mp ya])
  obtain ⟨F,zero,tends⟩ := connected_companion_normalized_ultralimit l (fun j y => W j (σ y j)) p bound
  have joint (y : U) (γ : ι → M) (gy : Tendsto (fun j => X j (γ j)) (l : Filter ι) (𝓝 (y:P))) :
      Tendsto (fun j => W j (γ j) - W j (σ p j)) (l : Filter ι) (𝓝 (F y)) := by
    obtain ⟨r,rp,control⟩ := law y
    have small : Tendsto (fun j => 2 * dist (X j (γ j)) (X j (σ y j))) (l : Filter ι) (𝓝 0) := by
      simpa only [dist_self,mul_zero] using (gy.dist (lim y)).const_mul 2
    have close : Tendsto (fun j => dist (W j (γ j)) (W j (σ y j))) (l : Filter ι) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ small
      filter_upwards [control,gy (ball_mem_nhds (y:P) rp),(lim y) (ball_mem_nhds (y:P) rp)] with j h gj sj
      exact h _ _ gj sj
    have inc : Tendsto (fun j => W j (γ j) - W j (σ y j)) (l : Filter ι) (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [dist_eq_norm,sub_zero] using close
    simpa only [sub_add_sub_cancel,zero_add] using inc.add (tends y)
  have lips (y : U) : ∃ r > 0, ∀ a b : U, dist (a:P) y < r → dist (b:P) y < r →
      dist (F a) (F b) ≤ 2 * dist (a:P) b := by
    obtain ⟨r,rp,control⟩ := law y
    refine ⟨r,rp,?_⟩
    intro a b ha hb
    apply le_of_tendsto_of_tendsto ((tends a).dist (tends b)) (((lim a).dist (lim b)).const_mul 2)
    filter_upwards [control,(lim a) (isOpen_ball.mem_nhds ha),(lim b) (isOpen_ball.mem_nhds hb)] with j h ar br
    simpa only [dist_sub_right] using h _ _ ar br
  refine ⟨σ p,F,lim p,zero,joint,lips,continuous_iff_continuousAt.mpr (fun y => ?_)⟩
  obtain ⟨r,rp,ctrl⟩ := lips y
  apply Metric.continuousAt_iff.mpr
  intro ε ep
  refine ⟨min r (ε/2),lt_min rp (half_pos ep),?_⟩
  intro z near
  have a : dist (z:P) y < r := near.trans_le (min_le_left _ _)
  have b : dist (z:P) y < ε/2 := near.trans_le (min_le_right _ _)
  exact (ctrl z y a (by simpa only [dist_self] using rp)).trans_lt (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_valued_companion_on_connected_limit

