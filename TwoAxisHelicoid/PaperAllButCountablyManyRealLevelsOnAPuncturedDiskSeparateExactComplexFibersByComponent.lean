import TwoAxisHelicoid.PaperFiniteValenceOrFiniteSignedPlanarCoverageOnASingleLevelDetectsMeromorphicExtension
import TwoAxisHelicoid.PaperSignedHeightCriticalFiberCountability
import TwoAxisHelicoid.PaperPhysicalConjugateGlobalOnLevelComponent
import Mathlib.Analysis.Complex.ReImTopology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex TopologicalSpace
open scoped Topology

/-- For a nonconstant genuine holomorphic height on a punctured disk, only
countably many real levels can contain a critical point. On every other
real level each connected component contains at most one material
parameter having any specified imaginary value. -/
theorem all_but_countably_many_levels_on_an_open_punctured_disk_separate_exact_complex_fibers_by_component
    {t:ℝ}(tp:0<t)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (non:∃p q:{z:ℂ|0<‖z‖ ∧ ‖z‖<t},(F p).re≠(F q).re):
    let Ω: Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
    let h:=fun z:Ω=>(F z).re
    ∃B:Set ℝ,B.Countable ∧ ∀c∉B,∀p q:h ⁻¹' {c},(F p.val).im=(F q.val).im→
      q∈connectedComponent p→p=q:=by
  classical
  intro Ω h
  let v:=fun z:Ω=>(F z).im
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let _ : PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp (complex_open_annulus_isPreconnected (le_refl (0:ℝ)))
  let _ : Nonempty Ω:=by
    let a:ℝ:=t/2
    have pos:0<a:=by dsimp [a];linarith
    refine ⟨⟨(a:ℂ),?_⟩⟩
    simp only [Ω,mem_ofPred_eq,norm_real,Real.norm_eq_abs,abs_of_pos pos]
    dsimp [a];constructor <;> linarith
  let e:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:Ω→ℂ)
  have coords:HasSignedHolomorphicHeightCharts h v:=by
    intro p
    refine ⟨e,1,mem_univ p,Or.inl rfl,?_⟩
    have eql:(intrinsicComplexHeightPair h v 1) ∘ e.symm=ᶠ[𝓝 (p:ℂ)]F:=by
      filter_upwards [op.mem_nhds p.property] with w hw
      have back:(e.symm w:ℂ)=w:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (Subtype.val:Ω→ℂ) ⟨⟨w,hw⟩,rfl⟩
      change (((F (e.symm w)).re:ℝ):ℂ)+I*(((1:ℝ)*(F (e.symm w)).im:ℝ):ℂ)=F w
      rw [back,one_mul,mul_comm I,re_add_im]
    exact (an p p.property).congr eql.symm
  obtain ⟨B,count,reg⟩:=coords.countable_critical_values non
  refine ⟨B,count,?_⟩
  intro c outside p q same comp
  have inj:=(real_conjugate_embeds_regular_component h v p (fun z _=>reg _ outside z.val z.property)).1.injective
  have eq: (⟨p,mem_connectedComponent⟩:connectedComponent p)=⟨q,comp⟩:=inj same
  exact congrArg Subtype.val eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_but_countably_many_levels_on_an_open_punctured_disk_separate_exact_complex_fibers_by_component
