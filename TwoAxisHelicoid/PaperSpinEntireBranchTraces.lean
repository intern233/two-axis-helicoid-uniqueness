import TwoAxisHelicoid.PaperSpinBranchTraceExtension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter
open scoped Topology

theorem spinBranchFinite_removable (S : Finset ℂ) (f : ℂ→ℂ)
    (regular : ∀ z∉S,AnalyticAt ℂ f z)
    (limits : ∀ z∈S,∃ c : ℂ,Tendsto f (𝓝[≠] z) (𝓝 c)) :
    ∃ F : ℂ→ℂ,(∀ z,AnalyticAt ℂ F z) ∧ ∀ z∉S,F z=f z := by
  classical
  let F := fun z=>if h : z∈S then (limits z h).choose else f z
  have untouched (z : ℂ) (hz : z∉S) : F z=f z := by simp [F,hz]
  have holoOff (z : ℂ) (hz : z∉S) : AnalyticAt ℂ F z := by
    apply (regular z hz).congr
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (untouched w hw).symm
  refine ⟨F,?_,untouched⟩
  intro z
  by_cases hz : z∈S
  · have away : ∀ᶠ w in 𝓝[≠] z,w∉S := by
      have openSet := (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (show z∉S.erase z from Finset.notMem_erase _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds openSet,self_mem_nhdsWithin] with w clean ne
      exact fun present=>clean (Finset.mem_erase.mpr ⟨ne,present⟩)
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (away.mono fun w h=>(holoOff w h).differentiableAt)
    apply continuousAt_iff_punctured_nhds.mpr
    change Tendsto F (𝓝[≠] z) (𝓝 (F z))
    rw [show F z=(limits z hz).choose by simp [F,hz]]
    exact (limits z hz).choose_spec.congr' (away.mono fun w h=>(untouched w h).symm)
  · exact holoOff z hz

/-- Every meromorphic section satisfying the explicit simple branch-divisor
conditions has a decomposition in terms of two entire functions on the
base plane. The odd function is reconstructed using the actual involution. -/
theorem spinBranchSection_entire_traces {S D : Finset ℂ} (sub : D⊆S) {s : ℂ→ℂ→ℂ} (sec : SpinBranchFiniteSection S D s) :
    ∃ a b : ℂ→ℂ,(∀ x,AnalyticAt ℂ a x) ∧ (∀ x,AnalyticAt ℂ b x) ∧
      (∀ x∉S,a x=spinBranchTraceEven S s x ∧ b x=spinBranchTraceOdd S D s x) ∧
      ∀ x∉S,∀ y,(x,y)∈spinBranchAffineCurve S → s x y=a x+y*b x/spinBranchPolynomial D x := by
  obtain ⟨a,ha,ea⟩ := spinBranchFinite_removable S (spinBranchTraceEven S s)
    (fun x hx=>(spinBranchTraces_regular sec x hx).1) (fun x hx=>by
      obtain ⟨a,b,h,_⟩ := spinBranchTraces_base_limit sec x hx
      exact ⟨a,h⟩)
  obtain ⟨b,hb,eb⟩ := spinBranchFinite_removable S (spinBranchTraceOdd S D s)
    (fun x hx=>(spinBranchTraces_regular sec x hx).2) (fun x hx=>by
      obtain ⟨a,b,_,h⟩ := spinBranchTraces_base_limit sec x hx
      exact ⟨b,h⟩)
  refine ⟨a,b,ha,hb,fun x hx=>⟨ea x hx,eb x hx⟩,?_⟩
  intro x hx y curve
  obtain ⟨even,odd⟩ := spinBranchTraces_on_sheet D s x y curve
  have den := (spinBranchPolynomial_ne_zero D x).mpr (fun h=>hx (sub h))
  have root := (spinBranchPolynomial_ne_zero S x).mpr hx
  have ny : y≠0 := by
    change y^2=spinBranchPolynomial S x at curve
    intro zero
    exact root (by simpa [zero] using curve.symm)
  rw [ea x hx,eb x hx,even,odd]
  field_simp
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchFinite_removable
#print axioms TwoAxisHelicoid.Paper.spinBranchSection_entire_traces

