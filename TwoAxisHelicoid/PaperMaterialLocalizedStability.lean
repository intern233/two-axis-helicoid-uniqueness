import TwoAxisHelicoid.PaperLocalizedMaterialPicone

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff NormalGraphNorms

/-- Integrability of a quantity known only in an open chart and zero off
a compact subset. -/
theorem material_chart_integrable {U K : Set ℂ} (op : IsOpen U) (kc : IsCompact K)
    (sub : K⊆U) {f : ℂ→ℝ} (inside : ContinuousOn f U) (off : ∀ z∉K,f z=0) : Integrable f := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz:z∈K
    · exact inside.continuousAt (op.mem_nhds (sub hz))
    · exact continuousAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (kc.isClosed.isOpen_compl.mem_nhds hz) (fun t ht=>off t ht))
  exact cf.integrable_of_hasCompactSupport (HasCompactSupport.intro kc off)

/-- The geometric weak equation on a single chart gives the localized
energy inequality with its exact overlap correction. -/
theorem material_localized_stability_with_correction {U:Set ℂ} (op:IsOpen U)
    {H:ℂ→GraphHeightHessian} (hc:ContinuousOn H U)
    (sym:∀ z∈U,∀ x y,H z x y=H z y x) (slopes:∀ z∈U,∀ v:(ℂ→L[ℝ]ℝ),0≤H z (0,v) (0,v))
    {w:ℂ→ℝ} (sw:ContDiffOn ℝ ∞ w U) (positive:∀ z∈U,0<w z)
    (weak:∀ ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆U →
      ∫ z,H z (graphHeightJet w z) (graphHeightJet ψ z)=0)
    {χ φ:ℂ→ℝ} (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (sub:tsupport χ⊆U)
    (nonneg:∀ z,0≤χ z) (sf:ContDiff ℝ ∞ φ) :
    let Q:=fun z=>χ z*H z (graphHeightJet φ z) (graphHeightJet φ z)
    let B:=fun z=>(φ z^2/w z)*H z (graphHeightJet w z) (0,fderiv ℝ χ z)
    Integrable Q ∧ Integrable B ∧ 0≤(∫ z,Q z)+(∫ z,B z) := by
  intro Q B
  let ψ:=fun z=>χ z*(φ z^2/w z)
  obtain ⟨sψ,cψ,inside⟩:=material_localized_quotient_test op sc cc sub sf sw positive
  have conφ (z:ℂ) : ContinuousAt (graphHeightJet φ) z:=graphHeightJet_continuousAt sf.contDiffAt
  have iQ:Integrable Q:=by
    apply material_chart_integrable op cc sub
    · intro z hz
      exact (sc.continuous.continuousAt.mul (((hc.continuousAt (op.mem_nhds hz)).clm_apply (conφ z)).clm_apply (conφ z))).continuousWithinAt
    · intro z hz
      simp [Q,image_eq_zero_of_notMem_tsupport hz]
  have iB:Integrable B:=by
    apply material_chart_integrable op cc sub
    · intro z hz
      have near:=op.mem_nhds hz
      have cθ:=((sf.continuous.continuousAt.pow 2).div (sw.contDiffAt near).continuousAt (positive z hz).ne')
      have dχ : ContinuousAt (fun y:ℂ=>((0,fderiv ℝ χ y):GraphHeightJetSpace)) z :=
        continuousAt_const.prodMk (sc.contDiffAt.continuousAt_fderiv (by simp))
      exact (cθ.mul (((hc.continuousAt near).clm_apply (graphHeightJet_continuousAt (sw.contDiffAt near))).clm_apply dχ)).continuousWithinAt
    · intro z hz
      simp [B,fderiv_of_notMem_tsupport ℝ hz,show ((0,0):GraphHeightJetSpace)=0 from rfl]
  refine ⟨iQ,iB,?_⟩
  rw [←integral_add iQ iB,←weak ψ sψ cψ inside]
  apply integral_mono (graph_hessian_compact_integrable op hc sw sψ cψ inside) (iQ.add iB)
  intro z
  change H z (graphHeightJet w z) (graphHeightJet ψ z) ≤ Q z+B z
  by_cases hz:z∈tsupport χ
  · have h:=sub hz
    exact material_localized_picone_point (H z) (sym z h) (slopes z h)
      ((sw.contDiffAt (op.mem_nhds h)).differentiableAt (by simp))
      (sf.differentiable (by simp) z) (sc.differentiable (by simp) z) (positive z h) (nonneg z)
  · have nψ:z∉tsupport ψ:=by
      have eo:ψ =ᶠ[𝓝 z] (0:ℂ→ℝ):=Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)
        (fun t ht=>by simp [ψ,image_eq_zero_of_notMem_tsupport ht])
      exact notMem_tsupport_iff_eventuallyEq.mpr eo
    simp [Q,B,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz,
      graphHeightJet_zero_off_support ψ nψ,show ((0,0):GraphHeightJetSpace)=0 from rfl]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_localized_stability_with_correction
