import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperSmallPhysicalJetHessian
import TwoAxisHelicoid.PaperNormalJetSegmentEstimates
import TwoAxisHelicoid.PaperWeakGraphHessianFullStability

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

def physicalSecantOn (F:ℂ→PhysicalNormalFrameData) (u v:ℂ→ℝ) (z:ℂ):GraphHeightHessian:=
  secantGraphHessian (heightAreaFamily (F z)) (graphHeightJet u z) (graphHeightJet v z)

theorem continuous_physical_graph_covector {U:Set ℂ} (op:IsOpen U) (F:ℂ→PhysicalNormalFrameData)
    (c:ContinuousOn F U) (g:∀ z∈U,0<(F z).1) {u:ℂ→ℝ} (sm:ContDiffOn ℝ ∞ u U)
    (positive:∀ z∈U,0<heightGramFamily (F z) (graphHeightJet u z)) :
    ContinuousOn (fun z=>fderiv ℝ (heightAreaFamily (F z)) (graphHeightJet u z)) U := by
  intro z hz
  have h:=height_smooth_area_family (g z hz) (positive z hz)
  have q:=smooth_partial_jet_derivative (f:=heightAreaFamily) h
  have j:=graphHeightJet_continuousAt (sm.contDiffAt (op.mem_nhds hz))
  exact (q.continuousAt.comp (f:=fun y : ℂ => (F y,graphHeightJet u y)) (x:=z) ((c.continuousAt (op.mem_nhds hz)).prodMk j)).continuousWithinAt

theorem continuous_physical_secant_hessian {U:Set ℂ} (op:IsOpen U) (F:ℂ→PhysicalNormalFrameData)
    (c:ContinuousOn F U) (g:∀ z∈U,0<(F z).1) {u v:ℂ→ℝ} (su:ContDiffOn ℝ ∞ u U) (sv:ContDiffOn ℝ ∞ v U)
    (pos:∀ z∈U,∀ t∈Icc (0:ℝ) 1,0<heightGramFamily (F z) (graphJetSegment (graphHeightJet u z) (graphHeightJet v z) t)) :
    ContinuousOn (physicalSecantOn F u v) U := by
  apply unit_segment_average_continuousOn (G:=fun z t=>heightAreaFamilyHessian (F z) (graphJetSegment (graphHeightJet u z) (graphHeightJet v z) t))
  intro w hw
  have nh:=op.mem_nhds hw.1
  have a:=graphHeightJet_continuousAt (su.contDiffAt nh)
  have b:=graphHeightJet_continuousAt (sv.contDiffAt nh)
  have jet:ContinuousAt (fun q:ℂ×ℝ=>graphJetSegment (graphHeightJet u q.1) (graphHeightJet v q.1) q.2) w:=
    (a.comp continuousAt_fst).add (continuousAt_snd.smul ((b.comp continuousAt_fst).sub (a.comp continuousAt_fst)))
  exact ((height_area_family_hessian_continuous (g w.1 hw.1) (pos w.1 hw.1 w.2 hw.2)).comp (f:=fun a : ℂ×ℝ => (F a.1,graphJetSegment (graphHeightJet u a.1) (graphHeightJet v a.1) a.2)) (x:=w)
    (((c.continuousAt nh).comp continuousAt_fst).prodMk jet)).continuousWithinAt

theorem physical_secant_close_on_compact {U K:Set ℂ} (op:IsOpen U) (kc:IsCompact K) (sub:K⊆U)
    (F:ℂ→PhysicalNormalFrameData) (c:ContinuousOn F U) (g:∀ z∈U,0<(F z).1) {ε:ℝ} (ep:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ u v:ℂ→ℝ,
      (∀ z∈K,|u z|+‖fderiv ℝ u z‖<δ ∧ |v z|+‖fderiv ℝ v z‖<δ) →
      ∀ z∈K,(∀ t∈Icc (0:ℝ) 1,0<heightGramFamily (F z) (graphJetSegment (graphHeightJet u z) (graphHeightJet v z) t)) ∧
        ‖physicalSecantOn F u v z-heightAreaFamilyHessian (F z) 0‖≤ε := by
  obtain ⟨d,dp,small⟩:=small_physical_jet_hessian kc (fun z hz=>c.continuousAt (op.mem_nhds (sub hz))) (fun z hz=>g z (sub hz)) ep
  refine ⟨d/4,by positivity,?_⟩
  intro u v tiny z hz
  have nj (w:ℂ→ℝ) (sz:|w z|+‖fderiv ℝ w z‖<d/4):‖graphHeightJet w z‖<d/4:=by
    change max ‖w z‖ ‖fderiv ℝ w z‖<d/4
    rw [max_lt_iff,Real.norm_eq_abs]
    exact ⟨by linarith [norm_nonneg (fderiv ℝ w z)],by linarith [abs_nonneg (w z)]⟩
  let j:=graphJetSegment (graphHeightJet u z) (graphHeightJet v z)
  have st (t:ℝ) (ht:t∈Icc (0:ℝ) 1):=small z hz (j t)
    (graph_segment_stays_small (nj u (tiny z hz).1) (nj v (tiny z hz).2) ht)
  refine ⟨fun t ht=>(st t ht).1,?_⟩
  apply unit_average_norm_distance (G:=fun t=>heightAreaFamilyHessian (F z) (j t)) _ (fun t ht=>(st t ht).2.le)
  intro t ht
  have cont:=height_area_family_hessian_continuous (g z (sub hz)) (st t ht).1
  exact (cont.comp (f:=fun y : ℝ => (F z,j y)) (x:=t) (continuousAt_const.prodMk (graphJetSegment_hasDerivAt _ _ t).continuousAt)).continuousWithinAt

end TwoAxisHelicoid.Paper
