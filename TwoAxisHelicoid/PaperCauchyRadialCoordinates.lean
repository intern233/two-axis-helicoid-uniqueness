import TwoAxisHelicoid.PaperTwoLinesGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- The logarithmic radius and half the unit direction determine a
physical limit away from the puncture for every Cauchy sequence. -/
theorem cauchy_radial_coordinates_converge_in_punctured_space
    {v:ℕ→E3} (away:∀ n,v n≠0)
    (radii:CauchySeq (fun n=>Real.log ‖v n‖))
    (angles:CauchySeq (fun n=>(1/2:ℝ) • (‖v n‖⁻¹ • v n))) :
    ∃ y:E3,y≠0 ∧ Tendsto v atTop (𝓝 y) := by
  obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete radii
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete angles
  have lr : Tendsto (fun n=>Real.exp (Real.log ‖v n‖)) atTop (𝓝 (Real.exp R)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hR
  have norms : Tendsto (fun n=>‖v n‖) atTop (𝓝 (Real.exp R)) := by
    simpa only [Real.exp_log (norm_pos_iff.mpr (away _))] using lr
  have dir : Tendsto (fun n=>(2:ℝ) • ((1/2:ℝ) • (‖v n‖⁻¹ • v n))) atTop (𝓝 ((2:ℝ) • u)) :=
    tendsto_const_nhds.smul hu
  have total:=norms.smul dir
  have ident (n:ℕ) : ‖v n‖ • ((2:ℝ) • ((1/2:ℝ) • (‖v n‖⁻¹ • v n)))=v n := by
    rw [smul_smul (2:ℝ) (1/2:ℝ),show (2:ℝ)*(1/2)=1 by norm_num,one_smul,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (away n)),one_smul]
  have hv : Tendsto v atTop (𝓝 (Real.exp R • ((2:ℝ) • u))) :=
    total.congr (fun n =>ident n)
  refine ⟨_,?_,hv⟩
  have eq := tendsto_nhds_unique hv.norm norms
  intro zero
  rw [zero,norm_zero] at eq
  exact (Real.exp_pos R).ne' eq.symm

end TwoAxisHelicoid.Paper
