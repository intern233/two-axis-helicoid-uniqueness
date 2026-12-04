import TwoAxisHelicoid.PaperSummedMaterialEnergy
import TwoAxisHelicoid.PaperWeakChartPhysicalStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff NormalGraphNorms

def materialChartTrial {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ} (G:MaterialDiskRoutes ι o Ω)
    (D:G.Edge→ℤ) (χ:ι→ℂ→ℝ) (w:ℤ→ℝ) (φ:ℂ→ℝ) (i:ι) (s:ℤ) (z:ℂ) : ℝ :=
  φ z*materialChartWeight G D χ w i s z

def MaterialWordCharts.secantEnergy {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G:MaterialDiskRoutes ι o Ω} {N:ℕ} {D:G.Edge→ℤ} {H:ℂ→Set ℝ} {P:ι→(ℂ→ℝ)→Prop}
    (C:MaterialWordCharts G N D H P) (F:ℂ→PhysicalNormalFrameData)
    (χ:ι→ℂ→ℝ) (w:ℤ→ℝ) (φ:ℂ→ℝ) (i:ι) (s:ℤ) (z:ℂ) : ℝ := by
  classical
  let jet:=graphHeightJet (materialChartTrial G D χ w φ i s) z
  exact if h:s∈integerWordWindow D (N+1) then χ i z*
    physicalSecantOn F (C.lower ⟨s,h⟩ i) (C.upper ⟨s,h⟩ i) z jet jet else 0

/-- The actual weak equations in a finite material atlas give nonnegative
total secant energy, with uniform error in the Hessian independent of the
word-window size and of all its physical displacements. -/
theorem material_atlas_secant_energy_nonnegative {ι:Type} [Fintype ι] {o:ℂ} {Ω:Set ℂ}
    (G:MaterialDiskRoutes ι o Ω) [DecidableEq G.Edge] (ho:o∈Ω) (op:IsOpen Ω)
    (Y:ℂ→Fin 3→ℝ) (geom:∀ z∈Ω,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
        ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    (χ:ι→ℂ→ℝ) (weights:∀ i,ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
      tsupport (χ i)⊆G.disk i ∧ ∀ z,0≤χ i z)
    (φ:ℂ→ℝ) (sf:ContDiff ℝ ∞ φ)
    (partition:∀ z∈tsupport φ,(∑ i,χ i z)=1 ∧ ∀ e:ℂ,(∑ i,fderiv ℝ (χ i) z e)=0)
    {ε:ℝ} (ep:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ (n N:ℕ), 1≤N → Fintype.card G.Edge*n+Fintype.card G.Edge≤N →
    ∀ (D:G.Edge→ℤ) (H:ℂ→Set ℝ) (C:MaterialWordCharts G N D H (fun i u=>
      ContDiffOn ℝ ∞ u (G.disk i) ∧ PhysicalSheetWeakAreaEquation Y u (G.disk i) ∧
      ∀ z∈G.disk i, |u z|+‖fderiv ℝ u z‖<δ)),
    let F:=physicalConformalFrame Y
    let S:Finset ℤ:=(integerWordWindow_finite D (N+1)).toFinset
    let Q:=C.secantEnergy F χ (bufferedMaterialAmplitude n D) φ
    Integrable (fun z=>∑ i,∑ s∈S,Q i s z) ∧ 0≤(∫ z,∑ i,∑ s∈S,Q i s z) ∧
      ∀ i,∀ s:integerWordWindow D (N+1),∀ z∈G.disk i,
        ‖physicalSecantOn F (C.lower s i) (C.upper s i) z-heightAreaFamilyHessian (F z) 0‖≤ε := by
  classical
  obtain ⟨d,dp,raw⟩:=compact_weak_chart_physical_stability op G.compact_region (G.region_inside ho) Y geom ep
  refine ⟨d,dp,?_⟩
  intro n N pos wide D H C F S Q
  let w:=bufferedMaterialAmplitude n D
  let A:=fun z=>heightAreaFamily (F z)
  let B:=fun i s z=>C.fluxField A χ w φ z i s (fderiv ℝ (χ i) z)
  have localData (i:ι) (s:integerWordWindow D (N+1)) :=
    raw (G.disk i) isOpen_ball (fun _ hz=>G.disk_mem hz) (C.lower s i) (C.upper s i)
      (C.lower_property s i).1 (C.upper_property s i).1 (C.lower_property s i).2.1 (C.upper_property s i).2.1
      (fun z hz=>⟨(C.physical s i z hz).2.2,(C.lower_property s i).2.2 z hz,(C.upper_property s i).2.2 z hz⟩)
  have sums:=nonnegative_summed_material_energy S Q B (by
    intro i s hs
    have inWindow:s∈integerWordWindow D (N+1):=by simpa [S] using hs
    let test:=materialChartTrial G D χ w φ i s
    have st:ContDiff ℝ ∞ test:=sf.mul (materialChartWeight_smooth G D χ (fun i=>(weights i).1) w i s)
    have pair:=(localData i ⟨s,inWindow⟩).2 (χ i) test (weights i).1 (weights i).2.1
      (weights i).2.2.1 (weights i).2.2.2 st
    have qeq:Q i s=fun z=>χ i z*physicalSecantOn F (C.lower ⟨s,inWindow⟩ i) (C.upper ⟨s,inWindow⟩ i) z
        (graphHeightJet test z) (graphHeightJet test z):=by
      funext z
      simp only [Q,MaterialWordCharts.secantEnergy,dite_eq_left inWindow]
      rfl
    have beq:B i s=fun z=>separationFlux (A z) (C.lower ⟨s,inWindow⟩ i) (C.upper ⟨s,inWindow⟩ i) z
        (test z) (fderiv ℝ (χ i) z):=by
      funext z
      simp only [B,MaterialWordCharts.fluxField,dite_eq_left inWindow]
      rfl
    rw [qeq,beq]
    exact pair)
    (C.physical_flux_cancels A χ (fun i=>(weights i).2.2.1) φ partition n pos wide)
  exact ⟨sums.1,sums.2,fun i s=> (localData i s).1⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_atlas_secant_energy_nonnegative
