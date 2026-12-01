import TwoAxisHelicoid.PaperSpinAnalyticTransport
import TwoAxisHelicoid.PaperAllMultiplierSections
import Mathlib.Analysis.Meromorphic.Basic

/-! Meromorphic sections are expressed using the actual line-bundle
trivializations and the actual quotient Riemann-surface coordinates.
The equivalent plane description is a theorem, not a definition of meromorphy. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

/-- The ordinary local fiber coefficient in a genuine holomorphic bundle
trivialization, expressed in the actual base complex coordinate. -/
def multiplierMeromorphicLocalCoefficient (S : MultiplierLineSection L χ)
    (q : PeriodTorus L) (z : ℂ) : ℂ :=
  ((analyticMultiplierBundleCore L χ).localTriv q
    (multiplierBundleSectionMap L χ S ((chartAt ℂ q).symm z))).2

def MultiplierMeromorphicSection (S : MultiplierLineSection L χ) : Prop :=
  ∀ q,MeromorphicAt (multiplierMeromorphicLocalCoefficient L χ S q) (chartAt ℂ q q)

theorem multiplierMeromorphicLocalCoefficient_germ (S : MultiplierLineSection L χ)
    (q : PeriodTorus L) :
    multiplierMeromorphicLocalCoefficient L χ S q=ᶠ[𝓝 (chartAt ℂ q q)] multiplierSectionPlane L χ S := by
  let e := chartAt ℂ q
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ q))] with z hz
  change ((analyticMultiplierBundleCore L χ).localTriv q
    ⟨e.symm z,multiplierBundleFiberEquiv L χ (e.symm z) (S (e.symm z))⟩).2 = _
  rw [analyticMultiplierBundle_local_section]
  congr 1
  have hs := e.map_target hz
  dsimp only [multiplierChartLift]
  split_ifs with h
  · exact e.right_inv hz
  · exact (h hs).elim

theorem multiplierMeromorphicSection_iff (S : MultiplierLineSection L χ) :
    MultiplierMeromorphicSection L χ S ↔ MeromorphicOn (multiplierSectionPlane L χ S) univ := by
  constructor
  · intro h z _
    let q := periodTorusProjection L z
    let f := multiplierSectionPlane L χ S
    have ha : MeromorphicAt f (chartAt ℂ q q) :=
      (h q).congr ((multiplierMeromorphicLocalCoefficient_germ L χ S q).filter_mono nhdsWithin_le_nhds)
    obtain ⟨ν,hν⟩ := period_torus_projection_chart_translate L z
    have hv : chartAt ℂ q q=z+ν.1 := hν.self_of_nhds
    rw [hv] at ha
    have hh : MeromorphicAt (fun w => f (w+ν.1)) z :=
      meromorphicAt_comp_add_const_iff_meromorphicAt.mpr ha
    have he : (fun w => f (w+ν.1))=fun w => paritySign (χ ν)*f w :=
      funext fun w => multiplierSectionPlane_translate L χ S w ν
    rw [he] at hh
    have hk : paritySign (χ ν)≠0 := by
      rcases zmod_two_cases (χ ν) with h | h <;> simp [h,paritySign_zero,paritySign_one]
    apply (meromorphicAt_const_smul_iff_meromorphicAt hk).mp
    simpa only [Pi.smul_def,smul_eq_mul] using hh
  · intro h q
    exact (h _ (mem_univ _)).congr
      ((multiplierMeromorphicLocalCoefficient_germ L χ S q).symm.filter_mono nhdsWithin_le_nhds)

theorem multiplierBundle_section_square (S : MultiplierLineSection L χ) (z : ℂ) :
    (show ℂ from multiplierBundleFiberEquiv L χ (periodTorusProjection L z)
      (S (periodTorusProjection L z)))^2 = multiplierSectionPlane L χ S z^2 := by
  let q := periodTorusProjection L z
  let w := multiplierChartLift L q q
  have hw : periodTorusProjection L w=q := multiplierChartLift_proj L q q
  let ν : L.lattice := ⟨w-z,QuotientAddGroup.eq_iff_sub_mem.mp hw⟩
  have he : z+ν.1=w := by dsimp [ν];ring
  rw [multiplierBundleFiberEquiv_section]
  change multiplierSectionPlane L χ S w^2=multiplierSectionPlane L χ S z^2
  rw [← he,multiplierSectionPlane_translate,mul_pow,paritySign_sq,one_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierMeromorphicSection_iff
#print axioms TwoAxisHelicoid.Paper.multiplierBundle_section_square
