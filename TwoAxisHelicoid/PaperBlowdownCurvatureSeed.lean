import TwoAxisHelicoid.PaperCurvatureEscape
import TwoAxisHelicoid.PaperBlowdownLocalDisks

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped ContDiff Manifold

/-- If the actual curvature of a raw paper surface is unbounded, its
homothetic shrinkings have curvature diverging at a convergent sequence
on the unit sphere. The dilations, centers and nonzero limiting point
are constructed from the original geometry, not postulated as part of
a lamination interface. -/
theorem paper_unbounded_curvature_blowdown_seed (s : PaperSurface)
    (unbounded : ¬ ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q≤K) :
    ∃ (a : ℕ → ℝ) (p : ℕ → s.carrier) (v : E3),
      (∀ n, 0<a n) ∧ Tendsto a atTop (𝓝 0) ∧ ‖v‖=1 ∧
      (∀ n, ‖a n • coordinateToEuclidean (s.position (p n))‖=1) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 v) ∧
      Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) (p n)) atTop atTop := by
  let X := coordinateToEuclidean ∘ s.position
  choose p far large using fun n : ℕ =>
    paper_unbounded_curvature_escapes s unbounded ((n:ℝ)+1) ((n:ℝ)+1)
  have positive (n : ℕ) : 0<‖X (p n)‖ := lt_of_lt_of_le (by positivity) (far n)
  let a := fun n => ‖X (p n)‖⁻¹
  have ap (n : ℕ) : 0<a n := inv_pos.2 (positive n)
  have escapes : Tendsto (fun n => ‖X (p n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (by linarith : (n:ℝ)≤(n:ℝ)+1) (far n)) tendsto_natCast_atTop_atTop
  have shrinks : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp escapes
  have unit (n : ℕ) : ‖a n • X (p n)‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ap n)]
    exact inv_mul_cancel₀ (positive n).ne'
  obtain ⟨v,hv,φ,increasing,converges⟩ := (isCompact_sphere (0:E3) 1).tendsto_subseq
    (fun n => (mem_sphere_zero_iff_norm.mpr (unit n)))
  have blowup : Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) (p n)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    have scale := positive_surface_dilation_curvature s.regular_charts s.minimal (ap n) 0 (p n)
    simp only [sub_zero] at scale
    rw [scale]
    dsimp [a]
    rw [div_inv_eq_mul]
    have curv : 0 ≤ surfaceCurvatureScale s.position (p n) := by linarith [large n]
    have normOne : 1≤‖X (p n)‖ := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (far n)
    have mono := mul_le_mul_of_nonneg_left normOne curv
    nlinarith [large n]
  exact ⟨a ∘ φ,p ∘ φ,v,fun n => ap (φ n),shrinks.comp increasing.tendsto_atTop,
    mem_sphere_zero_iff_norm.mp hv,fun n => unit (φ n),converges,blowup.comp increasing.tendsto_atTop⟩

/-- The actual unbounded-curvature seed also satisfies the fixed-scale
local disk prerequisite away from the collapsed core, at every positive
distance from the origin. No limiting foliation or common direction is
asserted by this prerequisite. -/
theorem paper_unbounded_blowdown_local_disk_seed (s : PaperSurface)
    (unbounded : ¬ ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q≤K) :
    ∃ (a : ℕ → ℝ) (p : ℕ → s.carrier) (v : E3),
      (∀ n, 0<a n) ∧ Tendsto a atTop (𝓝 0) ∧ ‖v‖=1 ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 v) ∧
      Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) (p n)) atTop atTop ∧
      ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ c : E3, δ≤‖c‖ →
        ∃ ρ∈Ioo (δ/8) (δ/4), ∀ q : s.carrier,
          a n • coordinateToEuclidean (s.position q)∈ball c ρ →
          let V := connectedComponentIn
            ((fun w => a n • coordinateToEuclidean (s.position w)) ⁻¹' ball c ρ) q
          ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
            ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V := by
  obtain ⟨a,p,v,positive,shrinks,unit,_,conv,blowup⟩ := paper_unbounded_curvature_blowdown_seed s unbounded
  refine ⟨a,p,v,positive,shrinks,unit,conv,blowup,?_⟩
  intro δ δp
  filter_upwards [paper_blowdowns_uniform_local_disks s a positive shrinks δp] with n hn
  intro c hc
  obtain ⟨ρ,bounds,all⟩ := hn c hc
  exact ⟨ρ,bounds,fun q hq => (all q hq).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_unbounded_curvature_blowdown_seed
#print axioms TwoAxisHelicoid.Paper.paper_unbounded_blowdown_local_disk_seed
