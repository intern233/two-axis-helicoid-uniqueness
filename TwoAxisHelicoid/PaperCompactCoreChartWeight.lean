import TwoAxisHelicoid.PaperCompactChartLogLaplacian
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex Manifold Laplacian
open scoped Topology ContDiff Manifold

/-- A single choice of the coefficient of squared physical radius controls the
logarithmic defining function on a chart neighbourhood of every point of the
compact closure. Regularity is stated intrinsically on the original surface. -/
theorem compact_core_uniform_chart_weight {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {X:M→E3} {ρ:M→ℝ}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (sr:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ)
    (regular:∀ q,ρ q=0→mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) ρ q≠0)
    (e:M→OpenPartialHomeomorph M ℂ) (cover:∀ p,p∈(e p).source)
    (maximal:∀ p,e p∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M)
    (imm:∀ p z,z∈(e p).target→Injective (fderiv ℝ (X ∘ (e p).symm) z))
    {K:Set M} (ck:IsCompact K):
    ∃ b:ℝ,0≤b ∧ ∀ q∈K,∃ p:M,∃ D:TopologicalSpace.Opens ℂ,
      q∈(e p).source ∧ e p q∈D ∧ (D:Set ℂ)⊆(e p).target ∧
      ∀ z∈D,0<ρ ((e p).symm z)→(Δ (fun w=>Real.log (ρ ((e p).symm w)))) z ≤
        4*b*‖fderiv ℝ (X ∘ (e p).symm) z 1‖^2 := by
  classical
  have atPoint(p:M):∃ C:ℝ,∃ D:TopologicalSpace.Opens ℂ,0≤C ∧ e p p∈D ∧ (D:Set ℂ)⊆(e p).target ∧
      ∀ z∈D,0<ρ ((e p).symm z)→(Δ (fun w=>Real.log (ρ ((e p).symm w)))) z ≤
        C*‖fderiv ℝ (X ∘ (e p).symm) z 1‖^2 := by
    let E:=e p
    let H:=ρ ∘ E.symm
    let Y:=X ∘ E.symm
    obtain ⟨d,dp,within⟩:=Metric.mem_nhds_iff.mp (E.open_target.mem_nhds (E.map_source (cover p)))
    let A:=closedBall (E p) (d/2)
    let D:TopologicalSpace.Opens ℂ:=⟨ball (E p) (d/2),isOpen_ball⟩
    have sub:A⊆E.target:=(closedBall_subset_ball (half_lt_self dp)).trans within
    let Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞:=
      {toPartialEquiv:=E.symm.toPartialEquiv,open_source:=E.open_target,open_target:=E.open_source,
       contMDiffOn_toFun:=contMDiffOn_symm_of_mem_maximalAtlas (maximal p),contMDiffOn_invFun:=contMDiffOn_of_mem_maximalAtlas (maximal p)}
    have smooth(z:ℂ)(hz:z∈A):ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ E.symm z:=
      contMDiffAt_symm_of_mem_maximalAtlas (maximal p) (sub hz)
    have smoothH(z:ℂ)(hz:z∈A):ContDiffAt ℝ ∞ H z:=((sr (E.symm z)).comp z (smooth z hz)).contDiffAt
    have w(z:ℂ)(hz:z∈A):ContDiffAt ℝ ∞ (fun t=>‖fderiv ℝ Y t 1‖^2) z:=by
      have sy:ContDiffAt ℝ ∞ Y z:=((sx (E.symm z)).comp z (smooth z hz)).contDiffAt
      exact ((sy.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).norm_sq (𝕜:=ℝ)
    have wp(z:ℂ)(hz:z∈A):0<‖fderiv ℝ Y z 1‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (fun h=>
      one_ne_zero ((imm p z (sub hz)) (h.trans (map_zero _).symm))))
    have noncritical(z:ℂ)(hz:z∈A)(zero:H z=0):fderiv ℝ H z≠0:=by
      intro hh
      apply regular (E.symm z) zero
      have comp:=mfderiv_comp z ((sr (E.symm z)).mdifferentiableAt (by simp))
        ((smooth z hz).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv,hh] at comp
      have onto:Surjective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) E.symm z):=
        ((PartialDiffeomorph.isLocalDiffeomorphAt (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) (n:=∞) Φ (sub hz)).mfderivToContinuousLinearEquiv (by simp)).surjective
      ext v
      obtain ⟨u,rfl⟩:=onto v
      exact (congrArg (fun T:ℂ→L[ℝ]ℝ=>T u) comp).symm
    obtain ⟨C,cp,bd⟩:=compact_normalized_log_laplacian_in_chart (K:=A) (isCompact_closedBall _ _) smoothH
      (fun z h=>(w z h).continuousAt.continuousWithinAt) wp noncritical
    exact ⟨C,D,cp,mem_ball_self (half_pos dp),ball_subset_closedBall.trans sub,
      fun z h=>bd z (ball_subset_closedBall h)⟩
  choose C D cn center dt bound using atPoint
  let O:=fun p=>(e p).source ∩ (e p) ⁻¹' (D p:Set ℂ)
  obtain ⟨F,fc⟩:=ck.elim_finite_subcover O (fun p=>(e p).isOpen_inter_preimage (D p).isOpen)
    (fun q _=>mem_iUnion.mpr ⟨q,cover q,center q⟩)
  let B:=∑ i ∈ F,C i
  have Bn:0≤B:=Finset.sum_nonneg (fun i _=>cn i)
  refine ⟨B/4,by positivity,?_⟩
  intro q hq
  obtain ⟨p,h⟩:=mem_iUnion.mp (fc hq)
  obtain ⟨hp,wherep⟩:=mem_iUnion.mp h
  refine ⟨p,D p,wherep.1,wherep.2,dt p,?_⟩
  intro z hz pos
  have le:C p≤B:=Finset.single_le_sum (fun i _=>cn i) hp
  have four:4*(B/4)=B:=by ring
  rw [four]
  exact (bound p z hz pos).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_core_uniform_chart_weight
