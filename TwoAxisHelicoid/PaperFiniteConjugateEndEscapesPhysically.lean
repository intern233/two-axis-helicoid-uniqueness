import TwoAxisHelicoid.PaperPropernessFromLogarithmicConjugateBound

noncomputable section
namespace TwoAxisHelicoid.Paper
open Bornology Function Metric Set Topology
open scoped Topology

/-- Approaching a finite omitted value of a continuous coordinate on a
proper spatial trace necessarily leaves each prescribed spatial ball. -/
theorem omitted_coordinate_value_escapes_spatially {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [ProperSpace E] (X : T → E) (hx : IsProperMap X)
    (v : T → ℝ) (cv : Continuous v) {b : ℝ} (miss : b ∉ range v) (R : ℝ) :
    ∃ δ > 0, ∀ q : T, |v q - b| < δ → R < ‖X q‖ := by
  let K := X ⁻¹' closedBall (0:E) R
  have compact : IsCompact K := hx.isCompact_preimage (isCompact_closedBall _ _)
  have out : b ∉ v '' K := fun hb => miss (image_subset_range _ _ hb)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp
    ((compact.image cv).isClosed.isOpen_compl.mem_nhds out)
  refine ⟨r,rp,fun q close => ?_⟩
  by_contra! bounded
  have inside : v q ∈ ball b r := by simpa only [Metric.mem_ball,Real.dist_eq] using close
  exact sub inside ⟨q,mem_closedBall_zero_iff.mpr bounded,rfl⟩

/-- A uniform logarithmic growth estimate relative to differences of the
coordinate on one sufficiently small neighbourhood of a boundary value
is incompatible with a proper spatial trace. -/
theorem no_local_log_growth_at_finite_coordinate_endpoint {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [ProperSpace E] (X : T → E) (hx : IsProperMap X)
    (v : T → ℝ) (cv : Continuous v) {b : ℝ} (bc : b ∈ closure (range v))
    (miss : b ∉ range v) {δ : ℝ} (dp : 0 < δ) {A : ℝ} (ann : 0 ≤ A) :
    ¬ ∀ p q : T, |v p-b|<δ → |v q-b|<δ →
      |Real.log (1+‖X q‖^2)-Real.log (1+‖X p‖^2)| ≤ A*|v q-v p| := by
  intro growth
  have nearby (d : ℝ) (hd : 0<d) : ∃ q : T, |v q-b|<d := by
    obtain ⟨t,⟨q,rfl⟩,bound⟩ := Metric.mem_closure_iff.mp bc d hd
    exact ⟨q,by simpa only [Real.dist_eq,abs_sub_comm] using! bound⟩
  obtain ⟨p,hp⟩ := nearby δ dp
  let C := Real.log (1+‖X p‖^2) + A*(2*δ)
  obtain ⟨z,zp,outside⟩ := omitted_coordinate_value_escapes_spatially X hx v cv miss (Real.exp C+1)
  obtain ⟨q,hq⟩ := nearby (min δ z) (lt_min dp zp)
  have qd := (lt_min_iff.mp hq).1
  have dist : |v q-v p| ≤ 2*δ := by
    calc
      |v q-v p| = |(v q-b)-(v p-b)| := by congr 1; ring
      _ ≤ |v q-b| + |v p-b| := abs_sub .. 
      _ ≤ _ := by linarith only [qd,hp]
  have bound := (le_abs_self _).trans ((growth p q hp qd).trans (mul_le_mul_of_nonneg_left dist ann))
  have logBound : Real.log (1+‖X q‖^2) ≤ C := by dsimp [C]; linarith only [bound]
  have expBound := Real.exp_le_exp.mpr logBound
  rw [Real.exp_log (show 0<1+‖X q‖^2 by positivity)] at expBound
  have large := outside q (lt_min_iff.mp hq).2
  nlinarith only [large,expBound,sq_nonneg (‖X q‖-1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.omitted_coordinate_value_escapes_spatially
#print axioms TwoAxisHelicoid.Paper.no_local_log_growth_at_finite_coordinate_endpoint
