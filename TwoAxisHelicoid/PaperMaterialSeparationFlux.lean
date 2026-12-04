import TwoAxisHelicoid.PaperMaterialTraceCancellation
import TwoAxisHelicoid.PaperOrderedGraphSecantStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology ContDiff NormalGraphNorms

abbrev MaterialSlope := ℂ→L[ℝ]ℝ

/-- The linear dependence of the Picone correction on the partition
derivative for an ordered physical pair. -/
def separationFlux (A:GraphHeightJetSpace→ℝ) (l u:ℂ→ℝ) (z:ℂ) (v:ℝ) : MaterialSlope→L[ℝ]ℝ :=
  (v^2/(u z-l z)) •
    (((secantGraphHessian A (graphHeightJet l z) (graphHeightJet u z))
      (graphHeightJet (u-l) z)).comp (ContinuousLinearMap.inr ℝ ℝ MaterialSlope))

theorem separationFlux_apply (A:GraphHeightJetSpace→ℝ) (l u:ℂ→ℝ) (z:ℂ) (v:ℝ) (d:MaterialSlope) :
    separationFlux A l u z v d = (v^2/(u z-l z)) *
      secantGraphHessian A (graphHeightJet l z) (graphHeightJet u z)
        (graphHeightJet (u-l) z) (0,d) := rfl

theorem separationFlux_zero (A:GraphHeightJetSpace→ℝ) (l u:ℂ→ℝ) (z:ℂ) :
    separationFlux A l u z 0=0 := by simp [separationFlux]

theorem separationFlux_germ (A:GraphHeightJetSpace→ℝ) {l u l' u':ℂ→ℝ} {z:ℂ} (v:ℝ)
    (low:l =ᶠ[𝓝 z] l') (high:u =ᶠ[𝓝 z] u') :
    separationFlux A l u z v=separationFlux A l' u' z v := by
  have jet {x y:ℂ→ℝ} (eq:x =ᶠ[𝓝 z] y) : graphHeightJet x z=graphHeightJet y z :=
    Prod.ext eq.eq_of_nhds eq.fderiv_eq
  unfold separationFlux
  rw [high.eq_of_nhds,low.eq_of_nhds,jet low,jet high,jet (high.sub low)]

def MaterialWordCharts.fluxField {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G:MaterialDiskRoutes ι o Ω} {N:ℕ} {D:G.Edge→ℤ} {H:ℂ→Set ℝ} {P:ι→(ℂ→ℝ)→Prop}
    (C:MaterialWordCharts G N D H P) (A:ℂ→GraphHeightJetSpace→ℝ)
    (χ:ι→ℂ→ℝ) (w:ℤ→ℝ) (φ:ℂ→ℝ) (z:ℂ) (i:ι) (s:ℤ) : MaterialSlope→L[ℝ]ℝ := by
  classical
  exact if h:s∈integerWordWindow D (N+1) then
    separationFlux (A z) (C.lower ⟨s,h⟩ i) (C.upper ⟨s,h⟩ i) z (φ z*materialChartWeight G D χ w i s z)
  else 0

theorem MaterialWordCharts.fluxField_zero_of_weight {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    {G:MaterialDiskRoutes ι o Ω} {N:ℕ} {D:G.Edge→ℤ} {H:ℂ→Set ℝ} {P:ι→(ℂ→ℝ)→Prop}
    (C:MaterialWordCharts G N D H P) (A:ℂ→GraphHeightJetSpace→ℝ)
    (χ:ι→ℂ→ℝ) (w:ℤ→ℝ) (φ:ℂ→ℝ) (z:ℂ) (i:ι) (s:ℤ)
    (off:materialChartWeight G D χ w i s z=0) : C.fluxField A χ w φ z i s=0 := by
  classical
  by_cases h:s∈integerWordWindow D (N+1) <;> simp [fluxField,h,off,separationFlux_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separationFlux_germ
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.fluxField_zero_of_weight
