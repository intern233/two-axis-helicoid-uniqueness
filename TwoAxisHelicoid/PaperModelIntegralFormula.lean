import TwoAxisHelicoid.PaperPhi0PathIntegral
import TwoAxisHelicoid.PiecewisePolygonalPaths

/-! Definition-Theorem 12.1: the integral defining the model exists at
each point and is independent of every choice of finite piecewise C1 path.
The coefficient is the unique holomorphic extension of the displayed formula. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set

theorem model_basepoint_not_lattice : (1 : ℂ)∉certifiedPeriodPair.lattice := by
  simpa [certifiedPeriodPair] using real_not_mem_rhombic_lattice_of_pos certifiedClosedParameters.height_pos
    (by norm_num : (0 : ℝ)<1) (by norm_num)

theorem model_integral_paths_nonempty {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) :
    Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) :=
  lattice_complement_piecewise_path_exists certifiedPeriodPair model_basepoint_not_lattice hz

theorem paper_model_integral_formula :
    AnalyticOnNhd ℂ paperPhi0 certifiedPeriodPair.latticeᶜ ∧
    (∀ z, z∉certifiedPeriodPair.lattice → z-a0∉certifiedPeriodPair.lattice →
      z+a0∉certifiedPeriodPair.lattice → paperPhi0 z=Phi0 z) ∧
    ∀ z, z∉certifiedPeriodPair.lattice →
      Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) ∧
      ∀ c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z,
        X0global z=fun j => (c.integral (fun w => paperPhi0 w j)).re :=
  ⟨paperPhi0_analytic,fun _ hz hm hp => paperPhi0_eq_displayed hz hm hp,
    fun _ hz => ⟨model_integral_paths_nonempty hz,X0global_eq_real_path_integral⟩⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.model_integral_paths_nonempty
#print axioms TwoAxisHelicoid.Paper.paper_model_integral_formula
