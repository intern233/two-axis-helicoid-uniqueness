import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperUniformJetNeighborhood
import TwoAxisHelicoid.PaperPhysicalNormalAreaJet

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Filter Topology MeasureTheory Complex Metric
open scoped Topology ContDiff

abbrev PhysicalNormalFrameData := ℝ × ℝ × ℝ

def heightAreaFamily (d:PhysicalNormalFrameData):PhysicalNormalHeightJet→ℝ:=
  physicalNormalGraphArea d.1 d.2.1 d.2.2

def heightGramFamily (d:PhysicalNormalFrameData):PhysicalNormalHeightJet→ℝ:=
  physicalNormalGraphGram d.1 d.2.1 d.2.2

def heightAreaFamilyHessian (d:PhysicalNormalFrameData) (p:PhysicalNormalHeightJet) :=
  fderiv ℝ (fderiv ℝ (heightAreaFamily d)) p

theorem height_smooth_gram_family {d:PhysicalNormalFrameData} {p:PhysicalNormalHeightJet} (dg:0<d.1) :
    ContDiffAt ℝ ∞ (Function.uncurry heightGramFamily) (d,p) := by
  unfold Function.uncurry heightGramFamily physicalNormalGraphGram normalGraphE normalGraphG normalGraphF
  fun_prop (disch := exact dg.ne')

theorem height_smooth_area_family {d:PhysicalNormalFrameData} {p:PhysicalNormalHeightJet}
    (dg:0<d.1) (pg:0<heightGramFamily d p) :
    ContDiffAt ℝ ∞ (Function.uncurry heightAreaFamily) (d,p) :=
  (height_smooth_gram_family dg).sqrt pg.ne'

theorem height_area_family_hessian_continuous {d:PhysicalNormalFrameData} {p:PhysicalNormalHeightJet}
    (dg:0<d.1) (pg:0<heightGramFamily d p) :
    ContinuousAt (Function.uncurry heightAreaFamilyHessian) (d,p) :=
  (smooth_partial_jet_derivative (f:=fun d=>fderiv ℝ (heightAreaFamily d))
    (smooth_partial_jet_derivative (f:=heightAreaFamily) (height_smooth_area_family dg pg))).continuousAt

theorem heightGramFamily_zero {d:PhysicalNormalFrameData} (dg:0<d.1) : 0<heightGramFamily d 0 := by
  simpa [heightGramFamily,physicalNormalGraphGram,normalGraphE,normalGraphF,normalGraphG] using mul_pos dg dg

/-- Over a compact set of regular conformal frames, all sufficiently
small jets remain regular and their true area Hessians are uniformly
close, in operator norm, to those of the zero section. -/
theorem small_physical_jet_hessian {X:Type*} [TopologicalSpace X] {K:Set X} (kc:IsCompact K)
    {F:X→PhysicalNormalFrameData} (cs:∀ z∈K,ContinuousAt F z) (metric:∀ z∈K,0<(F z).1)
    {ε:ℝ} (ep:0<ε) : ∃ δ:ℝ,0<δ ∧ ∀ z∈K,∀ p:PhysicalNormalHeightJet,‖p‖<δ →
      0<heightGramFamily (F z) p ∧ ‖heightAreaFamilyHessian (F z) p-heightAreaFamilyHessian (F z) 0‖<ε := by
  apply compact_uniform_jet_neighborhood kc
  intro z hz
  have cp:ContinuousAt (fun t:X×PhysicalNormalHeightJet=>(F t.1,t.2)) (z,0):=
    ((cs z hz).comp continuousAt_fst).prodMk continuousAt_snd
  have cz:ContinuousAt (fun t:X×PhysicalNormalHeightJet=>(F t.1,(0:PhysicalNormalHeightJet))) (z,0):=
    ((cs z hz).comp continuousAt_fst).prodMk continuousAt_const
  have pg:=heightGramFamily_zero (metric z hz)
  have h:=height_area_family_hessian_continuous (metric z hz) pg
  have hc:=h.comp (f:=fun t : X×PhysicalNormalHeightJet => (F t.1,t.2)) (x:=(z,0)) cp
  have h0:=h.comp (f:=fun t : X×PhysicalNormalHeightJet => (F t.1,(0:PhysicalNormalHeightJet))) (x:=(z,0)) cz
  have gc:ContinuousAt (fun t:X×PhysicalNormalHeightJet=>heightGramFamily (F t.1) t.2) (z,0):=
    (height_smooth_gram_family (p:=(0:PhysicalNormalHeightJet)) (metric z hz)).continuousAt.comp (f:=fun t : X×PhysicalNormalHeightJet => (F t.1,t.2)) (x:=(z,0)) cp
  have hn:ContinuousAt (fun t:X×PhysicalNormalHeightJet=>‖heightAreaFamilyHessian (F t.1) t.2-heightAreaFamilyHessian (F t.1) 0‖) (z,0):=
    (hc.sub h0).norm
  exact (gc.tendsto.eventually_const_lt pg).and (hn.tendsto.eventually_lt_const (by simpa using ep))

end TwoAxisHelicoid.Paper
