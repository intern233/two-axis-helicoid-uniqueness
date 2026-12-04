import TwoAxisHelicoid.PaperWeakChartPhysicalStability
import TwoAxisHelicoid.PaperMaterialFiberEnergyEstimate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace Matrix
open scoped ContDiff NormalGraphNorms

theorem physical_jacobi_potential_continuous {Ω:Set ℂ} (op:IsOpen Ω)
    (Y:ℂ→Fin 3→ℝ) (geom:∀ z∈Ω,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
      ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) :
    ContinuousOn (jacobiPotentialDensity Y) Ω := by
  have sn:ContDiffOn ℝ ∞ (harmonicChartNormal Y) Ω:=fun z hz=>by
    have a:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geom z hz).1 k)
    exact (harmonicChartNormal_data a (geom z hz).2.1 (geom z hz).2.2).1.contDiffAt.contDiffWithinAt
  have dir (e:ℂ):ContinuousOn (fun z=>planePartial e (harmonicChartNormal Y) z) Ω:=
    (sn.continuousOn_fderiv_of_isOpen op (by simp)).clm_apply continuousOn_const
  have squares (e:ℂ):ContinuousOn (fun z=>planePartial e (harmonicChartNormal Y) z ⬝ᵥ planePartial e (harmonicChartNormal Y) z) Ω:=
    continuousOn_finsetSum _ (fun k _=>((continuous_apply k).comp_continuousOn (dir e)).mul ((continuous_apply k).comp_continuousOn (dir e)))
  exact (squares 1).add (squares I)

/-- The potential, fixed cutoff partition and base test on one compact set
have bounds chosen before choosing the material diagram or Hessian tolerance. -/
theorem material_fixed_compact_bounds {ι:Type*} [Fintype ι] {K:Set ℂ} (kc:IsCompact K)
    (P φ:ℂ→ℝ) (χ:ι→ℂ→ℝ) (pc:ContinuousOn P K) (sf:ContDiff ℝ ∞ φ)
    (smooth:∀ i,ContDiff ℝ ∞ (χ i)) : ∃ M:ℝ, 1≤M ∧ ∀ z∈K,
    |P z|≤M ∧ |φ z|≤M ∧ |fderiv ℝ φ z 1|≤M ∧ |fderiv ℝ φ z I|≤M ∧
    (∑ i,|fderiv ℝ (χ i) z 1|)≤M ∧ (∑ i,|fderiv ℝ (χ i) z I|)≤M := by
  let d: (ℂ→ℝ)→ℂ→ℂ→ℝ:=fun f e z=>|fderiv ℝ f z e|
  let b:=fun e z=>∑ i,d (χ i) e z
  have cd (f:ℂ→ℝ) (s:ContDiff ℝ ∞ f) (e:ℂ):Continuous (d f e):=
    ((s.continuous_fderiv (by simp)).clm_apply continuous_const).abs
  have cb (e:ℂ):Continuous (b e):=continuous_finsetSum _ fun i _=>cd _ (smooth i) _
  have bound:=kc.bddAbove_image (((((pc.abs.add sf.continuous.abs.continuousOn).add
    (cd _ sf 1).continuousOn).add (cd _ sf I).continuousOn).add (cb 1).continuousOn).add (cb I).continuousOn)
  obtain ⟨M,hm⟩:=bound
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro z hz
  have h: |P z|+|φ z|+d φ 1 z+d φ I z+b 1 z+b I z≤ max 1 M:=(hm ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  have b0 (e:ℂ):0≤b e z:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  change |P z|≤ max 1 M ∧ |φ z|≤ max 1 M ∧ d φ 1 z≤ max 1 M ∧ d φ I z≤ max 1 M ∧ b 1 z≤ max 1 M ∧ b I z≤ max 1 M
  have d0 (e:ℂ):0≤d φ e z:=abs_nonneg _
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [abs_nonneg (P z),abs_nonneg (φ z),b0 1,b0 I,d0 1,d0 I]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_jacobi_potential_continuous
#print axioms TwoAxisHelicoid.Paper.material_fixed_compact_bounds
