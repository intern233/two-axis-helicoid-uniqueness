import TwoAxisHelicoid.PaperMaterialFluxTransport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff NormalGraphNorms

/-- The correction terms in the localized physical first variations cancel
pointwise on the entire parameter plane, including the cutoff boundary and
points outside the original test support. -/
theorem MaterialWordCharts.physical_flux_cancels {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G:MaterialDiskRoutes ι o Ω} [DecidableEq G.Edge] {N:ℕ} {D:G.Edge→ℤ} {H:ℂ→Set ℝ}
    {P:ι→(ℂ→ℝ)→Prop} (C:MaterialWordCharts G N D H P) (A:ℂ→GraphHeightJetSpace→ℝ)
    (χ:ι→ℂ→ℝ) (supported:∀ i,tsupport (χ i)⊆G.disk i) (φ:ℂ→ℝ)
    (partition:∀ z∈tsupport φ,(∑ i,χ i z)=1 ∧ ∀ e:ℂ,(∑ i,fderiv ℝ (χ i) z e)=0)
    (n:ℕ) (pos:1≤N) (wide:Fintype.card G.Edge*n+Fintype.card G.Edge≤N) (z:ℂ) :
    let w:=bufferedMaterialAmplitude n D
    let S:Finset ℤ:=(integerWordWindow_finite D (N+1)).toFinset
    ∑ i,∑ s∈S,C.fluxField A χ w φ z i s (fderiv ℝ (χ i) z)=0 := by
  classical
  intro w S
  by_cases outside:z∉tsupport φ
  · have val:=image_eq_zero_of_notMem_tsupport outside
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro s _
    by_cases h:s∈integerWordWindow D (N+1) <;> simp [fluxField,h,val,separationFlux_zero]
  have inside := not_not.mp outside
  have unity:=partition z inside
  obtain ⟨j,active⟩:∃ j,χ j z≠0:=by
    by_contra! none
    have bad:=unity.1
    simp [none] at bad
  have zj:=supported j (subset_tsupport (χ j) (show z∈Function.support (χ j) from active))
  apply cancel_translated_material_traces S (C.fluxField A χ w φ z) (fun i=>fderiv ℝ (χ i) z)
    j (fun i=>G.displacement D i j)
  · intro i s off
    have out:s∉integerWordWindow D (N+1):=by simpa [S] using off
    simp [fluxField,out]
  · intro i der s
    have zi:z∈G.disk i:=supported i (by
      by_contra off
      exact der (fderiv_of_notMem_tsupport ℝ off))
    exact C.fluxField_matches A χ supported φ n pos wide i j zi zj s
  · apply ContinuousLinearMap.ext
    intro e
    simpa using unity.2 e

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.physical_flux_cancels
