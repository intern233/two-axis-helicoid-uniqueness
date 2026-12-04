import TwoAxisHelicoid.PaperSpinSurfaceRegularStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology Manifold ContDiff Gradient BigOperators
open scoped SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- A genuine smooth scalar function can be perturbed while preserving regularity on a second compact set, arbitrarily little
and only inside a prescribed open set to have nondegenerate critical
points on any specified compact subset. -/
theorem compact_surface_morse_perturbation_preserving_regularity {K O : Set Y} (compact : IsCompact K)
    (op : IsOpen O) (inc : K ⊆ O) (f : Y→ℝ) (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {T : Set Y} (ct : IsCompact T) (rt : ∀ y∈T,spinSurfaceRegularAt f y)
    (ε : ℝ) (ep : 0<ε) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧
      HasCompactSupport (g-f) ∧ tsupport (g-f)⊆O ∧ (∀ y,|g y-f y|<ε) ∧ (∀ y∈T,spinSurfaceRegularAt g y) ∧
      ∀ y∈K,∃ a : Y,y∈(chartAt ℂ a).source ∧
        let c:=chartAt ℂ a
        gradient (g ∘ c.symm) (c y)=0 →
          (fderiv ℝ (gradient (g ∘ c.symm)) (c y)).det≠0 := by
  classical
  obtain ⟨J,_,a,V,L,B,windows,control,covers⟩ := finite_smooth_coordinate_cores compact op inc
  let c (j : J) := chartAt ℂ (a j)
  let G (p : J→ℂ) (y : Y) := f y + ∑ j, (toDual ℝ ℂ (p j)) (B j y)
  let F (j : J) (q : (J→ℂ) × ℂ) := G q.1 ((c j).symm q.2)
  have joint (a₀:Y) (p:J→ℂ) (z:ℂ) (hz:z∈(chartAt ℂ a₀).target) :
      ContDiffAt ℝ ∞ (fun w : (J→ℂ) × ℂ =>G w.1 ((chartAt ℂ a₀).symm w.2)) (p,z) := by
    have cs := smoothSurfaceChartInverse_at a₀ hz
    have fs := (sf.contMDiffAt.comp z cs).contDiffAt
    apply (fs.comp (p,z) contDiffAt_snd).add
    apply ContDiffAt.sum
    intro i _
    have d : ContDiffAt ℝ ∞ (fun q : (J→ℂ) × ℂ => toDual ℝ ℂ (q.1 i)) (p,z) :=
      (toDual ℝ ℂ).toContinuousLinearEquiv.contDiff.contDiffAt.comp _ ((ContinuousLinearMap.proj i : (J→ℂ) →L[ℝ] ℂ).contDiff.contDiffAt.comp _ contDiffAt_fst)
    have bn : ContDiffAt ℝ ∞ (B i ∘ (chartAt ℂ a₀).symm) z := ((control i).1.contMDiffAt.comp z cs).contDiffAt
    exact d.clm_apply (ContDiffAt.comp (g:=B i ∘ (chartAt ℂ a₀).symm) (f:=Prod.snd) (p,z) bn contDiffAt_snd)
  have smooth (j : J) (p : J→ℂ) (z : ℂ) (hz : z∈V j) : ContDiffAt ℝ ∞ (F j) (p,z) :=
    joint (a j) p z ((windows j).2.2.2 hz)
  have zero : G 0=f := by funext y;simp [G]
  have regP := spin_surface_compact_regular_stability G joint ct (p:=0) (zero ▸ rt)
  obtain ⟨r,rp,within⟩ := Metric.mem_nhds_iff.mp regP
  have tilt (i : J) (p : J→ℂ) (v : ℂ) : EqOn (fun z=>F i (p-Pi.single i v,z))
      (fun z=>F i (p,z)-(toDual ℝ ℂ v) z) (V i) := by
    intro z hz
    have one : (∑ j, (toDual ℝ ℂ ((Pi.single i v : J→ℂ) j)) (B j ((c i).symm z))) =
          (toDual ℝ ℂ v) z := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same,(control i).2.2.2 z hz]
      · intro j _ ne
        simp [Pi.single_eq_of_ne ne]
      · simp
    dsimp only [F,G,Pi.sub_apply]
    simp only [map_sub,sub_apply,Finset.sum_sub_distrib,one]
    abel
  let C := ⋃ i,tsupport (B i)
  have cc : IsCompact C := isCompact_iUnion (fun i=>(control i).2.1)
  obtain ⟨M,bound⟩ := cc.exists_bound_of_continuousOn
    (f:=fun y=>∑ i,‖B i y‖) (continuous_finsetSum _ (fun i _=>(control i).1.continuous.norm)).continuousOn
  let m := max M 0+1
  have mp : 0<m := by dsimp [m];positivity
  have normSum (y : Y) : (∑ i,‖B i y‖) ≤ m := by
    by_cases h : y∈C
    · have b := bound y h
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg _))] at b
      exact b.trans ((le_max_left _ _).trans (by dsimp [m];linarith))
    · have zero (j : J) : B j y=0 := notMem_tsupport_iff_eventuallyEq.mp (fun hy=>h (mem_iUnion.mpr ⟨j,hy⟩)) |>.self_of_nhds
      simp [zero,mp.le]
  obtain ⟨p,small,good⟩ := finite_chart_morse_parameters F V L (fun j=>(windows j).1)
    (fun j=>(windows j).2.1) (fun j=>(windows j).2.2.1) smooth tilt (min (ε/m) r) (lt_min (div_pos ep mp) rp)
  have contained : tsupport (G p - f) ⊆ C := by
    apply closure_minimal _ cc.isClosed
    intro y hy
    by_contra notin
    have zero (j : J) : B j y=0 := by
      by_contra bad
      exact notin (mem_iUnion.mpr ⟨j,subset_tsupport _ bad⟩)
    exact hy (by simp [G,zero])
  refine ⟨G p,?_,cc.of_isClosed_subset (isClosed_tsupport _) contained,
    contained.trans (iUnion_subset (fun i=>(control i).2.2.1)),?_,within (by simpa using lt_of_lt_of_le small (min_le_right _ _)),?_⟩
  · exact sf.add (contMDiff_finsetSum (fun j _=>(toDual ℝ ℂ (p j)).contDiff.contMDiff.comp (control j).1))
  · intro y
    rw [show G p y-f y=∑ j,(toDual ℝ ℂ (p j)) (B j y) by dsimp [G];abel,←Real.norm_eq_abs]
    calc
      _ ≤ ∑ j,‖(toDual ℝ ℂ (p j)) (B j y)‖ := norm_sum_le _ _
      _ ≤ ∑ j,‖p‖ * ‖B j y‖ := Finset.sum_le_sum (fun j _=>((toDual ℝ ℂ (p j)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm p j) (norm_nonneg _)))
      _ = ‖p‖ * ∑ j,‖B j y‖ := (Finset.mul_sum ..).symm
      _ ≤ ‖p‖*m := mul_le_mul_of_nonneg_left (normSum y) (norm_nonneg _)
      _ < ε := (lt_div_iff₀ mp).mp (lt_of_lt_of_le small (min_le_left _ _))
  · intro y hy
    obtain ⟨i,ys,yl⟩ := covers y hy
    exact ⟨a i,ys,good i _ yl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_surface_morse_perturbation_preserving_regularity
