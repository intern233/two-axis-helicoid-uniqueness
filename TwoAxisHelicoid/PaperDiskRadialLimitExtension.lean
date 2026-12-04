import TwoAxisHelicoid.PaperMaximalPointedProjectionDisk
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped NNReal

def diskRadialApproach (c z : ℂ) (n : ℕ) : ℂ :=
  c + (1 - 1 / ((n:ℝ) + 1)) • (z - c)

theorem diskRadialApproach_tendsto (c z : ℂ) :
    Tendsto (diskRadialApproach c z) atTop (𝓝 z) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  unfold diskRadialApproach
  simpa only [sub_zero,one_smul,add_sub_cancel] using (tendsto_const_nhds (x := c)).add (h.smul (tendsto_const_nhds (x := z - c)))

theorem diskRadialApproach_mem {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ closedBall c r) (n : ℕ) : diskRadialApproach c z n ∈ ball c r := by
  let t := 1 - 1 / ((n:ℝ) + 1)
  have nt : 0 ≤ t := by
    dsimp [t]
    have : 1 ≤ (n:ℝ) + 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) this]
  have lt : t < 1 := by dsimp [t]; have := one_div_pos.mpr (by positivity : (0:ℝ) < n+1); linarith
  change dist (c + t • (z-c)) c < r
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg nt]
  have bound : ‖z-c‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hz
  exact (mul_le_mul_of_nonneg_left bound nt).trans_lt (by nlinarith [mul_pos (sub_pos.mpr lt) hr])

/-- Interior Lipschitz control turns pointwise attainment of the radial limits
into a continuous right inverse on the closed disk, without assuming the
source space is complete. -/
theorem disk_inverse_extends_if_every_radius_converges {X : Type*} [MetricSpace X]
    {F : X → ℂ} (cf : Continuous F) {p : X} {r : ℝ} (hr : 0 < r)
    (L : PointedProjectionDisk F p r) {K : ℝ≥0} (lip : LipschitzOnWith K L.lift (ball (F p) r))
    (rad : ∀ z ∈ closedBall (F p) r, ∃ x : X,
      Tendsto (L.lift ∘ diskRadialApproach (F p) z) atTop (𝓝 x)) :
    ∃ g : ℂ → X, ContinuousOn g (closedBall (F p) r) ∧
      (∀ z ∈ closedBall (F p) r, F (g z) = z) ∧ EqOn g L.lift (ball (F p) r) := by
  classical
  let g (z : ℂ) : X := if hz : z ∈ closedBall (F p) r then Classical.choose (rad z hz) else p
  have cv {z : ℂ} (hz : z ∈ closedBall (F p) r) :
      Tendsto (L.lift ∘ diskRadialApproach (F p) z) atTop (𝓝 (g z)) := by
    simpa only [g,dite_eq_left hz] using Classical.choose_spec (rad z hz)
  have bound : LipschitzOnWith K g (closedBall (F p) r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto_of_tendsto' ((cv hx).dist (cv hy))
      (tendsto_const_nhds.mul ((diskRadialApproach_tendsto _ x).dist (diskRadialApproach_tendsto _ y)))
    intro n
    exact lip.dist_le_mul _ (diskRadialApproach_mem hr hx n) _ (diskRadialApproach_mem hr hy n)
  refine ⟨g,bound.continuousOn,?_,?_⟩
  · intro z hz
    apply tendsto_nhds_unique ((cf.tendsto _).comp (cv hz))
    apply (diskRadialApproach_tendsto (F p) z).congr
    intro n
    exact (L.right_inv _ (diskRadialApproach_mem hr hz n)).symm
  · intro z hz
    exact tendsto_nhds_unique (cv (ball_subset_closedBall hz))
      ((L.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp (diskRadialApproach_tendsto (F p) z))

/-- At least one boundary radius on the maximal inverse disk runs to a genuine
missing metric endpoint. Its image goes to exactly the specified boundary value. -/
theorem maximal_projection_has_missing_radial_end {X : Type*} [MetricSpace X]
    {F : X → ℂ} (hf : IsLocalHomeomorph F) (p : X) {R : ℝ}
    (fail : ¬ Nonempty (PointedProjectionDisk F p R)) {K : ℝ≥0}
    (lip : ∀ (r : ℝ) (L : PointedProjectionDisk F p r), LipschitzOnWith K L.lift (ball (F p) r)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ L : PointedProjectionDisk F p r,
      ∃ z ∈ sphere (F p) r, let u := L.lift ∘ diskRadialApproach (F p) z
        CauchySeq u ∧ (¬ ∃ x, Tendsto u atTop (𝓝 x)) ∧ Tendsto (F ∘ u) atTop (𝓝 z) := by
  classical
  obtain ⟨r,hr,rR,L,_,nr⟩ := maximal_pointed_projection_disk hf p fail
  have ex : ∃ z ∈ closedBall (F p) r, ¬ ∃ x, Tendsto (L.lift ∘ diskRadialApproach (F p) z) atTop (𝓝 x) := by
    by_contra! h
    exact nr (disk_inverse_extends_if_every_radius_converges hf.continuous hr L (lip r L) h)
  obtain ⟨z,hz,miss⟩ := ex
  have edge : z ∈ sphere (F p) r := by
    apply le_antisymm hz
    by_contra! inside
    exact miss ⟨L.lift z,(L.continuousOn.continuousAt (isOpen_ball.mem_nhds inside)).tendsto.comp
      (diskRadialApproach_tendsto (F p) z)⟩
  let v (n : ℕ) : ball (F p) r := ⟨diskRadialApproach (F p) z n,diskRadialApproach_mem hr hz n⟩
  have cv : CauchySeq v :=
    by
      obtain h := Metric.cauchySeq_iff.mp (diskRadialApproach_tendsto (F p) z).cauchySeq
      exact Metric.cauchySeq_iff.mpr (fun ε ep => h ε ep)
  have cu := ((lip r L).to_restrict.uniformContinuous.comp_cauchySeq cv)
  refine ⟨r,hr,rR,L,z,edge,?_⟩
  dsimp only
  refine ⟨cu,miss,(diskRadialApproach_tendsto (F p) z).congr ?_⟩
  intro n
  exact (L.right_inv _ (diskRadialApproach_mem hr hz n)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.maximal_projection_has_missing_radial_end
