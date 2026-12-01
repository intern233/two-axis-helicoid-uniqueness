import TwoAxisHelicoid.PaperModelStatements
import TwoAxisHelicoid.ActualGlobalImmersion
import TwoAxisHelicoid.LatticePoleSets

/-! The actual holomorphic extension of the displayed Weierstrass form
in Definition-Theorem 12.1. The raw finite-coordinate quotient `Phi0`
is identified away from its removable 0/0 expressions; the extension
and the model differential are proved at every point off the lattice. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
attribute [local irreducible] coordinateData

def paperPhi0 (z : ℂ) : Fin 3 → ℂ :=
  coordinateData t0 a0 1 certifiedClosedParameters.height_pos z

theorem paperPhi0_analytic : AnalyticOnNhd ℂ paperPhi0 certifiedPeriodPair.latticeᶜ :=
  fun _ hz => coordinateData_analyticAt certifiedClosedParameters.height_pos hz

theorem paperPhi0_periodic (z v : ℂ) (hv : v∈certifiedPeriodPair.lattice) :
    paperPhi0 (z+v)=paperPhi0 z :=
  coordinateData_add_lattice certifiedClosedParameters.height_pos z ⟨v,hv⟩

theorem paperPhi0_nonzero {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) : paperPhi0 z≠0 :=
  coordinateData_ne_zero certifiedClosedParameters.height_pos certifiedClosedParameters.abscissa_mem
    one_ne_zero hz

theorem paperPhi0_null {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) :
    (paperPhi0 z 0)^2+(paperPhi0 z 1)^2+(paperPhi0 z 2)^2=0 :=
  coordinateData_null certifiedClosedParameters.height_pos certifiedClosedParameters.abscissa_mem hz

theorem paperPhi0_eq_displayed {z : ℂ} (hz : z∉certifiedPeriodPair.lattice)
    (hm : z-a0∉certifiedPeriodPair.lattice) (hp : z+a0∉certifiedPeriodPair.lattice) :
    paperPhi0 z=Phi0 z := by
  let p := certifiedClosedParameters
  have ht := p.height_pos
  have hwa : (rhombicPeriodPair t0 ht).weierstrassP (a0 : ℂ)=
      ((Real.pi/t0 : ℝ) : ℂ)-thetaZeta t0 1 := by
    have hl := thetaG_eq_weierstrassP_of_pos ht ht a0
      (real_not_mem_rhombic_lattice_of_pos ht p.abscissa_mem.1 (by linarith [p.abscissa_mem.2]))
    have hG := p.vertical_closed
    rw [hl] at hG
    rw [thetaZeta_one]
    linear_combination hG
  unfold paperPhi0
  rw [coordinateData_eq_original ht p.abscissa_mem hz hm hp,hwa]
  ext j
  fin_cases j <;> simp [Phi0,g1,dh0,certifiedPeriodPair] <;> ring

theorem X0global_differential_all {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) :
    HasFDerivAt X0global (nullRealDerivative (paperPhi0 z)) z := by
  have h := (actual_global_conformal_harmonic_immersion certifiedClosedParameters.height_pos
    certifiedClosedParameters.abscissa_mem one_ne_zero certifiedClosedParameters.vertical_closed
    certifiedClosedParameters.horizontal_closed).2.2.2 z hz
  exact h.1.sub_const _

/-- Uniqueness is proved even among continuous extensions of the
finite-coordinate expression, so the holomorphic extension is forced. -/
theorem paperPhi0_unique_continuous_extension {F : ℂ → Fin 3 → ℂ}
    (hF : ContinuousOn F (certifiedPeriodPair.lattice : Set ℂ)ᶜ)
    (raw : ∀ z, z∉certifiedPeriodPair.lattice → z-a0∉certifiedPeriodPair.lattice →
      z+a0∉certifiedPeriodPair.lattice → F z=Phi0 z)
    {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) : F z=paperPhi0 z := by
  let A : Set ℂ := {0,(a0 : ℂ),-(a0 : ℂ)}
  have finite : A.Finite := by simp [A]
  have heq : F =ᶠ[𝓝[≠] z] paperPhi0 := by
    filter_upwards [latticePoleSet_punctured_avoids certifiedPeriodPair finite z] with w hw
    have hw0 : w∉certifiedPeriodPair.lattice :=
      fun h => hw ⟨0,by simp [A],by simpa using h⟩
    have hwm : w-a0∉certifiedPeriodPair.lattice :=
      fun h => hw ⟨(a0 : ℂ),by simp [A],h⟩
    have hwp : w+a0∉certifiedPeriodPair.lattice :=
      fun h => hw ⟨-(a0 : ℂ),by simp [A],by simpa using h⟩
    exact (raw w hw0 hwm hwp).trans (paperPhi0_eq_displayed hw0 hwm hwp).symm
  have hf : Tendsto F (𝓝[≠] z) (𝓝 (F z)) :=
    (hF.continuousAt (certifiedPeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hz)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hp : Tendsto paperPhi0 (𝓝[≠] z) (𝓝 (paperPhi0 z)) :=
    (paperPhi0_analytic z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hf ((tendsto_congr' heq).mpr hp)

/-- All points of the punctured torus, including ±a₀, use this same
nonzero holomorphic differential and the actual model immersion. -/
theorem paper_model_holomorphic_differential :
    AnalyticOnNhd ℂ paperPhi0 certifiedPeriodPair.latticeᶜ ∧
    (∀ z v, v∈certifiedPeriodPair.lattice → paperPhi0 (z+v)=paperPhi0 z) ∧
    ∀ z, z∉certifiedPeriodPair.lattice → paperPhi0 z≠0 ∧
      HasFDerivAt X0global (nullRealDerivative (paperPhi0 z)) z :=
  ⟨paperPhi0_analytic,paperPhi0_periodic,fun _ hz => ⟨paperPhi0_nonzero hz,X0global_differential_all hz⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperPhi0_eq_displayed
#print axioms TwoAxisHelicoid.Paper.paperPhi0_unique_continuous_extension
#print axioms TwoAxisHelicoid.Paper.paper_model_holomorphic_differential
