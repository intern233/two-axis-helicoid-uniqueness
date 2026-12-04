import TwoAxisHelicoid.PaperSpinAnalyticJetIncidence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter
open scoped Topology

variable {P I : Type*} [TopologicalSpace P] [Finite I] (G : SpinVaryingChartSystem P I)

/-- Separating all holomorphic sections by one fixed finite Taylor jet is an
open property of a compact family of holomorphic curve/line charts. This
allows the stabilizing pole order to be chosen only at the base parameter. -/
theorem spinVaryingCharts_separating_jets_open (K : I → Set ℂ)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆G.domain i)
    (mark : I) (origin : (0:ℂ)∈G.domain mark) {C : ℝ} (positive : 0<C)
    (covers : ∀ t,G.CoreCover K C t) (N : ℕ) : IsOpen {p | G.JetSeparates mark N p} := by
  classical
  apply isClosed_compl_iff.mp
  apply isClosed_iff_ultrafilter.mpr
  intro p l tlim bad separated
  have eventuallyBad : ∀ᶠ t in (l:Filter P),¬G.JetSeparates mark N t := bad
  have witness (t : P) : ∃ f : I→ℂ→ℂ, ¬G.JetSeparates mark N t →
      G.Coefficients t f ∧ (∀ i,MapsTo (f i) (G.domain i) (closedBall 0 1)) ∧
      (∃ i,∃ z∈K i,1/(2*C)≤‖f i z‖) ∧
      (∀ m : Fin N,spinTaylorCoefficient (f mark) m.val=0) := by
    by_cases h : G.JetSeparates mark N t
    · exact ⟨fun _ _=>0,fun nh=>(nh h).elim⟩
    · unfold SpinVaryingChartSystem.JetSeparates at h
      push Not at h
      obtain ⟨s,hs,hzero,i,z,hz,nz⟩ := h
      let b : ℂ := (2:ℂ)/(s i z)
      let v := fun j w=>b*s j w
      have large : v i z=2 := div_mul_cancel₀ _ nz
      obtain ⟨a,ap,_,hbound,hcore⟩ := spinVaryingCharts_normalization G K compact inside positive (covers t) v (G.scale hs b)
      have small : a≤1/2 := by
        have lim := mem_closedBall_zero_iff.mp (hbound i hz)
        change ‖(a:ℂ)*v i z‖≤1 at lim
        rw [large,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap] at lim
        norm_num at lim
        linarith
      refine ⟨fun j w=>(a:ℂ)*v j w,fun _=>⟨G.scale (G.scale hs b) a,hbound,hcore small,?_⟩⟩
      intro m
      rw [spinTaylorCoefficient_const_mul]
      change (a:ℂ)*spinTaylorCoefficient (fun w=>b*s mark w) m.val=0
      rw [spinTaylorCoefficient_const_mul,hzero m,mul_zero,mul_zero]
  choose f hf using witness
  have data := eventuallyBad.mono fun k h=>hf k h
  obtain ⟨g,hg,conv,derivs⟩ := spinVaryingCharts_montel G l id p tlim f
    (data.mono fun _ h=>h.1) (fun i=>data.mono fun _ h=>h.2.1 i)
  have zeros (m : Fin N) : spinTaylorCoefficient (g mark) m.val=0 :=
    tendsto_nhds_unique_of_eventuallyEq (derivs mark origin m.val) tendsto_const_nhds
      (data.mono fun _ h=>h.2.2.2 m)
  obtain ⟨i,z,hz,size⟩ := spinVaryingCharts_nonzero_core_limit G l K compact inside f g hg.1 conv
    (data.mono fun _ h=>h.2.2.1)
  rw [separated g hg zeros i z (inside i hz),norm_zero] at size
  exact (not_le_of_gt (by positivity : 0<1/(2*C))) size

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_separating_jets_open

