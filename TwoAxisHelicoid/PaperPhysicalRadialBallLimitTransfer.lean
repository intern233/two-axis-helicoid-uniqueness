import TwoAxisHelicoid.PaperPhysicalRadialSpeedComparison
import TwoAxisHelicoid.PaperCompactWiseRadialDistanceComparison
import TwoAxisHelicoid.PaperPhysicalSeparatorRadialMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ENNReal NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- A fixed compact trapping every finite radial ball of the disks also
traps the physical image of the corresponding limit ball. The cutoff
constant is harmless and all stages are taken on the original filter. -/
theorem smooth_physical_limit_radial_balls_remain_in_positive_compacts
    {ι M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (l:Filter ι) [l.NeBot] (T:E3→L[ℝ]ℝ) (X:ι→M→E3) (F:ι→ℂ→M)
    (sx:∀j,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ (X j)) (h:ι→SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (hs:∀j q v,Real.sqrt ((h j).inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) (X j) q v‖/‖X j q‖)
    (lf:∀K:Set ℂ,IsCompact K→∀ᶠ j in l,∀z∈K,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (F j) z)
    (trapped:∀ R:ℝ≥0,∃ C:Set E3,IsCompact C ∧ C⊆{v:E3|0<T v} ∧
      ∀ᶠ j in l,∀q:M,riemannianEDistOf (h j) (F j 0) q≤R → X j q∈C)
    {W:ℂ→E3} (sw:ContDiff ℝ ∞ W) (pos:∀z,0<T (W z)) (low:∀z v,T (W z)*‖v‖≤‖fderiv ℝ W z v‖)
    (conv:∀K:Set ℂ,IsCompact K→∀ n:ℕ,TendstoUniformlyOn
      (fun j=>iteratedFDeriv ℝ n (X j ∘ F j)) (iteratedFDeriv ℝ n W) l K)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (gs:∀z v,Real.sqrt (g.inner z v v)=‖fderiv ℝ W z v‖/‖W z‖)
    (R:ℝ≥0) :
    ∃ C:Set E3,IsCompact C ∧ C⊆{v:E3|0<T v} ∧ ∀z:ℂ,riemannianEDistOf g 0 z≤R→W z∈C:=by
  have ctl(K:Set ℂ)(kc:IsCompact K):∀ᶠ j in l,∀z∈K,
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (F j) z ∧ ∀v:ℂ,
      Real.sqrt ((h j).inner (F j z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F j) z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F j) z v))≤
        (4:ℝ≥0)*Real.sqrt (g.inner z v v):=by
    have j0:=compact_uniform_values_of_zero_jets (conv K kc 0)
    have j1:=compact_uniform_values_of_zero_jets (compact_uniform_jets_of_first_derivatives (conv K kc) 0)
    have bd:=physical_radial_speeds_eventually_le_four_times l T kc sw.continuous.continuousOn (fun z _=>pos z) (fun z _=>low z) j0 j1
    filter_upwards [bd,lf K kc] with j cap sj z hz
    refine ⟨sj z hz,?_⟩
    intro v
    rw [hs,gs]
    have chain:=mfderiv_comp z (((sx j) (F j z)).mdifferentiableAt (by simp)) ((sj z hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at chain
    have act:fderiv ℝ (X j ∘ F j) z v=mvfderiv 𝓘(ℝ,ℂ) (X j) (F j z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F j) z v):=DFunLike.congr_fun chain v
    rw [←act]
    exact cap z hz v
  obtain ⟨C,kc,sub,clip⟩:=trapped (4*(R+1))
  refine ⟨C,kc,sub,?_⟩
  intro z hz
  have strict:riemannianEDistOf g 0 z<((R+1:ℝ≥0):ℝ≥0∞):=hz.trans_lt (ENNReal.coe_lt_coe.mpr (by simp))
  have inside:=eventual_distance_comparison_along_a_near_minimizer l g h F 4 ctl strict
  have singleton:IsCompact ({z}:Set ℂ):=isCompact_singleton
  have tend:= (compact_uniform_values_of_zero_jets (conv {z} singleton 0)).tendsto_at (mem_singleton z)
  apply kc.isClosed.mem_of_tendsto tend
  filter_upwards [inside,clip] with j near hj
  apply hj _ _
  simpa only [ENNReal.coe_mul] using near

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_physical_limit_radial_balls_remain_in_positive_compacts
