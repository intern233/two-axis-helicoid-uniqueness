import TwoAxisHelicoid.PaperExteriorHeightPole
import TwoAxisHelicoid.UnivalentAnalyticRegularity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology

/-- A genuine univalent analytic height on a round annulus whose image
contains an exterior disk forces the annulus to be punctured and its
physical height differential to have a double pole. No choice of a
holomorphic inverse branch is a hypothesis. -/
theorem height_double_pole_of_univalent_exterior_image {r R L : ℝ} (hr : 0≤r)
    {W : ℂ→ℂ} (an : AnalyticOnNhd ℂ W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (inj : InjOn W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (covers : ∀ u : ℂ,L<‖u‖ → u∈W '' {z : ℂ | r<‖z‖ ∧ ‖z‖<R}) :
    r=0 ∧ MeromorphicAt W 0 ∧ meromorphicOrderAt W 0=((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv W) 0 ∧ meromorphicOrderAt (deriv W) 0=((-2:ℤ):WithTop ℤ) := by
  classical
  let U := {z : ℂ | r<‖z‖ ∧ ‖z‖<R}
  have ou : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let g (u : ℂ) := if h : u∈W '' U then h.choose else 0
  have val {u : ℂ} (h : u∈W '' U) : g u∈U ∧ W (g u)=u := by
    dsimp only [g]
    rw [dite_eq_left h]
    exact h.choose_spec
  have dag {u : ℂ} (h : u∈W '' U) : AnalyticAt ℂ g u := by
    let p := g u
    have hp : p∈U := (val h).1
    have eq : W p=u := (val h).2
    have ne := TwoAxisHelicoid.univalent_analytic_deriv_ne_zero ou an inj hp
    let s := (an p hp).hasStrictDerivAt.localInverse _ _ _ ne
    have ag : AnalyticAt ℂ s u := by simpa only [← eq] using (an p hp).analyticAt_localInverse ne
    have sr : ∀ᶠ y in 𝓝 u, W (s y)=y := by simpa only [← eq] using (an p hp).hasStrictDerivAt.eventually_right_inverse ne
    have sp : s u=p := by simpa only [← eq] using ((an p hp).hasStrictDerivAt.eventually_left_inverse ne).self_of_nhds
    have mem : ∀ᶠ y in 𝓝 u,s y∈U := ag.continuousAt.preimage_mem_nhds (ou.mem_nhds (sp.symm ▸ hp))
    apply ag.congr
    filter_upwards [sr,mem] with y hy sy
    have gy := val (show y∈W '' U from ⟨s y,sy,hy⟩)
    exact inj sy gy.1 (hy.trans gy.2.symm)
  have v : ∀ᶠ z : ℂ in 𝓝[≠] 0, z≠0 ∧ z⁻¹∈W '' U := by
    have far := (tendsto_inv₀_nhdsNE_zero (α:=ℂ)).eventually (eventually_cobounded_le_norm (E:=ℂ) (L+1))
    filter_upwards [self_mem_nhdsWithin,far] with z hn big
    exact ⟨hn,covers _ (by change L+1≤‖z⁻¹‖ at big; linarith)⟩
  apply height_double_pole_of_round_exterior_inverse hr W (fun z => g z⁻¹)
    (fun z hz hz' => (an z ⟨hz,hz'⟩).continuousAt)
  · filter_upwards [v] with z h
    exact (dag h.2).differentiableAt.comp z (differentiableAt_inv h.1)
  · filter_upwards [v] with z h
    exact ⟨(val h.2).1.1,(val h.2).1.2,(val h.2).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.height_double_pole_of_univalent_exterior_image
