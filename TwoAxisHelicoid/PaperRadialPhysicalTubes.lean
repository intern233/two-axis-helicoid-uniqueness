import TwoAxisHelicoid.PaperCauchyRadialCoordinates
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
namespace TwoAxisHelicoid.Paper
open Metric Filter Set Topology
open scoped Topology

/-- Intrinsic balls around a convergent sequence shrink into any prescribed
physical neighborhood when the physical map is continuously reconstructed
from a nonexpanding observable. -/
theorem physical_tubes_of_lipschitz_coordinates {M V W : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace V] [PseudoMetricSpace W]
    {F : M → V} (lip : LipschitzWith 1 F) {G : V → W} {u : ℕ → M} {v : V}
    (coord : Tendsto (F ∘ u) atTop (𝓝 v)) (recon : ContinuousAt G v)
    (e : ℝ) (ep : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : M,
      dist q (u n) < d → dist (G (F q)) (G v) < e := by
  obtain ⟨b,bp,inside⟩ := Metric.continuousAt_iff.mp recon e ep
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp coord (b / 2) (by linarith)
  refine ⟨b / 2,by linarith,N,?_⟩
  intro n hn q near
  apply inside
  have contraction : dist (F q) (F (u n)) ≤ dist q (u n) := by
    simpa using lip.dist_le_mul q (u n)
  have limit := hN n hn
  change dist (F (u n)) v < b / 2 at limit
  linarith only [dist_triangle (F q) (F (u n)) v,contraction,near,limit]

/-- The physical nonzero limit of a radially Cauchy sequence also controls
whole small metric balls, as needed to trap short paths in a regular disk. -/
theorem radial_coordinates_control_physical_tubes {M : Type*} [PseudoMetricSpace M]
    {X : M → E3} (away : ∀ p, X p ≠ 0)
    (lr : LipschitzWith 1 (fun p => Real.log ‖X p‖))
    (ld : LipschitzWith 1 (fun p => (1/2:ℝ) • (‖X p‖⁻¹ • X p)))
    {u : ℕ → M} (cauchy : CauchySeq u) :
    ∃ z : E3, z ≠ 0 ∧ Tendsto (X ∘ u) atTop (𝓝 z) ∧
      ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : M,
        dist q (u n) < d → dist (X q) z < e := by
  let F := fun p : M => (Real.log ‖X p‖, (1/2:ℝ) • (‖X p‖⁻¹ • X p))
  let G := fun w : ℝ × E3 => Real.exp w.1 • ((2:ℝ) • w.2)
  have lip : LipschitzWith 1 F := by simpa only [max_self,F] using lr.prodMk ld
  have cont : Continuous G := (Real.continuous_exp.comp continuous_fst).smul ((continuous_const (y:=(2:ℝ))).smul continuous_snd)
  have ident (p : M) : G (F p) = X p := by
    dsimp only [F,G]
    rw [Real.exp_log (norm_pos_iff.mpr (away p)), smul_smul (2:ℝ) (1/2:ℝ),
      show (2:ℝ)*(1/2)=1 by norm_num, one_smul, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (away p)), one_smul]
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (lip.uniformContinuous.comp_cauchySeq cauchy)
  have physical : Tendsto (X ∘ u) atTop (𝓝 (G v)) :=
    (cont.continuousAt.tendsto.comp hv).congr (fun n => ident (u n))
  obtain ⟨z,zp,hz⟩ := cauchy_radial_coordinates_converge_in_punctured_space (fun n => away (u n))
    (lr.uniformContinuous.comp_cauchySeq cauchy) (ld.uniformContinuous.comp_cauchySeq cauchy)
  have eq : G v = z := tendsto_nhds_unique physical hz
  refine ⟨z,zp,hz,?_⟩
  intro e ep
  obtain ⟨d,dp,N,tube⟩ := physical_tubes_of_lipschitz_coordinates lip hv cont.continuousAt e ep
  exact ⟨d,dp,N,fun n hn q hq => by simpa only [ident,eq] using tube n hn q hq⟩

end TwoAxisHelicoid.Paper
