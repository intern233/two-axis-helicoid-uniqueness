import TwoAxisHelicoid.PaperRawAnnularHorizontalData
import TwoAxisHelicoid.PaperHorizontalPolePair
import TwoAxisHelicoid.PaperRawFiniteGaussLimit
import TwoAxisHelicoid.NullGaussLogSymmetry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- In any specified oriented punctured end chart of the actual embedded minimal
punctured torus, a double pole of the actual height differential forces an
essential singularity of the actual Gauss map. No contained axis is required. -/
theorem raw_height_pole_forces_essential_gauss {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2 : ℤ) : WithTop ℤ) →
    ¬ MeromorphicAt (immersionGaussMap Y) 0 := by
  let _ := S
  intro E hE
  let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
  intro _ hh ho gm
  obtain ⟨around, inj, cont, null, P, data⟩ := raw_annular_horizontal_chart_data hM normal hS E hE
  let g := immersionGaussMap Y
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  have gn : ∀ᶠ z in 𝓝[≠] (0:ℂ), g z ≠ 0 := by
    filter_upwards [hn,null] with z nz nn
    exact nullGauss_ne_zero_of_height nn nz
  have nt : meromorphicOrderAt g 0 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero gm).mpr gn
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp nt
  have ord : meromorphicOrderAt g 0 = (k : WithTop ℤ) := hk.symm
  by_cases zero : k = 0
  · subst k
    obtain ⟨u, au, un, eq⟩ := (meromorphicOrderAt_eq_int_iff gm).mp ord
    have gEq : u =ᶠ[𝓝[≠] (0:ℂ)] g := by
      filter_upwards [eq] with z eqz
      simpa using eqz.symm
    exact un (raw_height_pole_excludes_finite_nonzero_gauss hM normal hS E hE hh ho u au gEq)
  · obtain ⟨A,B,am,ao,ab,eq⟩ := physical_horizontal_pole_pair Y null hh ho gm ord zero P data
    have hpos := Int.natAbs_pos.mpr zero
    exact embedded_chart_excludes_horizontal_pole_pair around inj cont (by omega : 1 < k.natAbs + 1) am ao ab eq

end TwoAxisHelicoid.Paper
