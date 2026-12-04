import TwoAxisHelicoid.PaperIntrinsicAnalyticHeightPair
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.Univalent
import Mathlib.Topology.IsLocalHomeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff

/-- In genuine local coordinates given by the two heights, a spatial
chart function that was analytic in the original parameter is smooth
as a function of the two actual height values. -/
theorem analytic_spatial_factor_through_height_pair {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : M → E) (u v : M → ℝ) (p : M) (e : OpenPartialHomeomorph M ℂ) (ps : p∈e.source)
    (s : ℝ) (sign : s=1 ∨ s = -1) (aX : AnalyticAt ℝ (X ∘ e.symm) (e p))
    (an : AnalyticAt ℂ (intrinsicComplexHeightPair u v s ∘ e.symm) (e p))
    (coord : IsLocalHomeomorphOn (fun q => (u q,v q)) {p}) :
    ∃ Z : (ℝ×ℝ) → E, ContDiffAt ℝ ∞ Z (u p,v p) ∧ X =ᶠ[𝓝 p] fun q => Z (u q,v q) := by
  obtain ⟨b,bs,eq⟩ := coord p (mem_singleton _)
  let f := intrinsicComplexHeightPair u v s ∘ e.symm
  let c := e p
  have ct : c∈e.target := e.map_source ps
  have ev : e.symm c=p := e.left_inv ps
  let U := e.target ∩ e.symm ⁻¹' b.source
  have near : U∈𝓝 c := inter_mem (e.open_target.mem_nhds ct)
    ((e.symm.continuousAt ct).preimage_mem_nhds (ev.symm ▸ b.open_source.mem_nhds bs))
  have inj : InjOn f U := by
    intro z hz w hw fw
    have re := congrArg Complex.re fw
    have im := congrArg Complex.im fw
    simp only [f,Function.comp_apply,intrinsicComplexHeightPair_re] at re
    simp only [f,Function.comp_apply,intrinsicComplexHeightPair_im] at im
    have sv : v (e.symm z) = v (e.symm w) := by rcases sign with h|h <;> simpa [h] using im
    have be : b (e.symm z) = b (e.symm w) := (congrFun eq _).symm.trans ((Prod.ext re sv).trans (congrFun eq _))
    exact e.symm.injOn hz.1 hw.1 (b.injOn hz.2 hw.2 be)
  have df := deriv_ne_zero_of_analyticAt_of_injOn an near inj
  let g := an.hasStrictDerivAt.localInverse f (deriv f c) c df
  have gc : AnalyticAt ℂ g (f c) := an.analyticAt_localInverse df
  have left : ∀ᶠ z in 𝓝 c, g (f z) = z := an.hasStrictDerivAt.eventually_left_inverse df
  let H := fun t : ℝ×ℝ => (t.1:ℂ) + I*((s*t.2:ℝ):ℂ)
  have smooth : ContDiff ℝ ∞ H := ofRealCLM.contDiff.comp contDiff_fst |>.add (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)))
  let Z := X ∘ e.symm ∘ g ∘ H
  have atBase : H (u p,v p)=f c := congrArg (intrinsicComplexHeightPair u v s) ev.symm
  have gz : g (H (u p,v p))=c := atBase ▸ left.self_of_nhds
  have smoothX : ContDiffAt ℝ ∞ (X ∘ e.symm) (g (H (u p,v p))) := by rw [gz]; exact aX.contDiffAt
  have smoothG : ContDiffAt ℝ ∞ g (H (u p,v p)) := by rw [atBase]; exact gc.restrictScalars.contDiffAt
  refine ⟨Z,smoothX.comp (f := g ∘ H) (u p,v p) (smoothG.comp _ smooth.contDiffAt),?_⟩
  filter_upwards [(e.continuousAt ps).eventually left,e.open_source.mem_nhds ps] with q valid qs
  change X q = X (e.symm (g (H (u q,v q))))
  have val : H (u q,v q) = f (e q) := congrArg (intrinsicComplexHeightPair u v s) (e.left_inv qs).symm
  rw [val,valid,e.left_inv qs]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_spatial_factor_through_height_pair
