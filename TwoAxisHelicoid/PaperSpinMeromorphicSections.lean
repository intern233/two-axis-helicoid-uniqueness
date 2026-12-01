import TwoAxisHelicoid.PaperMultiplierMeromorphicSections
import TwoAxisHelicoid.PaperMeromorphicSquareParity

/-! Actual spin-line meromorphic sections, defined by local coefficients
in holomorphic trivializations, and the literal two square tests of Lemma8.4.
No hypothesis identifies the section's character or its Arf invariant. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
variable (E : PeriodTorus L → Type*)
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
variable (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
  ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩)

def spinMeromorphicLocalCoefficient (S : ∀ b,E b) (q : PeriodTorus L) (z : ℂ) : ℂ :=
  ((analyticMultiplierBundleCore L χ).localTriv q
    (G.symm ⟨(chartAt ℂ q).symm z,S ((chartAt ℂ q).symm z)⟩)).2

def SpinMeromorphicSection (S : ∀ b,E b) : Prop :=
  ∀ q,MeromorphicAt (spinMeromorphicLocalCoefficient L χ E G S q) (chartAt ℂ q q)

def spinOddPullbackSection (S : ∀ b,E b) : MultiplierLineSection L χ :=
  fun q => (multiplierBundleFiberEquiv L χ q).symm (spinModelPullbackSection L χ E G hG S q)

def spinSectionPlane (S : ∀ b,E b) : ℂ → ℂ :=
  multiplierSectionPlane L χ (spinOddPullbackSection L χ E G hG S)

theorem spinMeromorphicLocalCoefficient_eq (S : ∀ b,E b) (q : PeriodTorus L) :
    spinMeromorphicLocalCoefficient L χ E G S q=
      multiplierMeromorphicLocalCoefficient L χ (spinOddPullbackSection L χ E G hG S) q := by
  funext z
  simp only [spinMeromorphicLocalCoefficient,multiplierMeromorphicLocalCoefficient,
    multiplierBundleSectionMap,spinOddPullbackSection,LinearEquiv.apply_symm_apply,
    spinModelPullbackSection_total L χ E G hG]

theorem spinMeromorphicSection_iff_plane (S : ∀ b,E b) :
    SpinMeromorphicSection L χ E G S ↔ MeromorphicOn (spinSectionPlane L χ E G hG S) univ := by
  unfold SpinMeromorphicSection
  simp_rw [spinMeromorphicLocalCoefficient_eq L χ E G hG]
  exact multiplierMeromorphicSection_iff L χ _

theorem spinSectionPlane_automorphy (S : ∀ b,E b) (z : ℂ) (ν : L.lattice) :
    spinSectionPlane L χ E G hG S (z+ν)=paritySign (χ ν)*spinSectionPlane L χ E G hG S z :=
  multiplierSectionPlane_translate L χ _ z ν

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] in
/-- A local unit frame really is a holomorphic section of the constructed
actual atlas; the local coefficients above are not formal scalar labels. -/
theorem spinLocalUnitFrame_holomorphic (q b : PeriodTorus L)
    (hb : b∈((analyticMultiplierBundleCore L χ).localTriv q).baseSet) :
    let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y => G ⟨y,((analyticMultiplierBundleCore L χ).localTriv q).symm y 1⟩) b := by
  let _ := (G.chartedSpace : ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
  let e := (analyticMultiplierBundleCore L χ).localTriv q
  let : MemTrivializationAtlas e := ⟨⟨q,rfl⟩⟩
  have hs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y => (⟨y,e.symm y 1⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)) b := by
    have hh := (e.contMDiffOn_symm (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr hb : (b,(1:ℂ))∈e.target))
    apply (hh.comp b (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hb] with y hy
    exact e.mk_symm hy 1
  exact (spinModelHomeomorph_holomorphic L χ E G).contMDiffAt.comp b hs

include hG in
theorem spinLocalUnitFrame_nonzero (q b : PeriodTorus L)
    (hb : b∈((analyticMultiplierBundleCore L χ).localTriv q).baseSet) :
    G ⟨b,((analyticMultiplierBundleCore L χ).localTriv q).symm b 1⟩≠⟨b,0⟩ := by
  let e := (analyticMultiplierBundleCore L χ).localTriv q
  obtain ⟨g,hg⟩ := hG b
  have hg0 : G ⟨b,0⟩=⟨b,0⟩ := by rw [hg,map_zero]
  intro he
  have hz : e.symm b 1=0 := Bundle.TotalSpace.mk_injective b
    (G.injective (he.trans hg0.symm))
  have h := congrArg (e.continuousLinearEquivAt ℂ b hb) hz
  have hm : e.continuousLinearEquivAt ℂ b hb (e.symm b 1)=1 :=
    (e.continuousLinearEquivAt ℂ b hb).apply_symm_apply 1
  rw [hm,map_zero] at h
  exact one_ne_zero h

variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (hμG : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v)

include hG hμG in
theorem spinSectionPlane_square (S : ∀ b,E b) (z : ℂ) :
    spinSectionPlane L χ E G hG S z^2=
      (show ℂ →L[ℂ] ℂ from (μ ⟨periodTorusProjection L z,S (periodTorusProjection L z)⟩).2) 1 := by
  let q := periodTorusProjection L z
  have he : G ⟨q,spinModelPullbackSection L χ E G hG S q⟩=⟨q,S q⟩ := by
    rw [spinModelFiberEquiv_total L χ E G hG]
    exact congrArg (fun v : E q => (⟨q,v⟩ : Bundle.TotalSpace ℂ E))
      ((spinModelFiberEquiv L χ E G hG q).apply_symm_apply (S q))
  have h := congrArg (fun v : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from v.2) 1)
    (hμG ⟨q,spinModelPullbackSection L χ E G hG S q⟩)
  rw [he] at h
  have hs := multiplierBundle_section_square L χ (spinOddPullbackSection L χ E G hG S) z
  simp only [spinOddPullbackSection,LinearEquiv.apply_symm_apply] at hs
  change (show ℂ →L[ℂ] ℂ from (μ ⟨q,S q⟩).2) 1=
    (show ℂ from spinModelPullbackSection L χ E G hG S q)^2*1 at h
  exact hs.symm.trans (by simpa only [mul_one] using h.symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMeromorphicSection_iff_plane
#print axioms TwoAxisHelicoid.Paper.spinLocalUnitFrame_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinSectionPlane_square
