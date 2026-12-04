import TwoAxisHelicoid.PaperSpinSmoothFamilyWienerLift
import TwoAxisHelicoid.PaperSpinBeltramiLocalAngle
import TwoAxisHelicoid.PaperSpinBeltramiJacobian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff

structure SpinLocalBeltramiFamily (μ : ℝ × ℂ → ℂ) (p : ℝ) where
  time : Set ℝ
  time_open : IsOpen time
  center : p ∈ time
  disk : Set ℂ
  disk_open : IsOpen disk
  origin : (0:ℂ)∈disk
  chart : time → ℂ ≃ₜ ℂ
  dz : time → ℂ → ℂ
  dz_ne : ∀ t z, dz t z ≠ 0
  chart_joint : Continuous (fun v : time × ℂ => chart v.1 v.2)
  inv_joint : Continuous (fun v : time × ℂ => (chart v.1).symm v.2)
  dz_joint : Continuous (fun v : time × ℂ => dz v.1 v.2)
  beltrami : ∀ t z, z∈disk → HasFDerivAt (chart t)
    (spinWirtingerLinear (dz t z) (μ (t.1,z) * dz t z)) z

def spinSmallFamilyTime (a : ℝ → SpinWienerSeries) : Set ℝ :=
  {t | ‖a t‖ < (1:ℝ)/8}

def spinSmallFamilyParameter (a : ℝ → SpinWienerSeries) (t : spinSmallFamilyTime a) : SpinSmallBeltrami :=
  ⟨a t.1,t.2⟩

def spinSmallFamilyPair (a : ℝ → SpinWienerSeries) (v : spinSmallFamilyTime a × ℂ) : SpinSmallBeltrami × ℂ :=
  (spinSmallFamilyParameter a v.1,v.2)

theorem spinSmallFamilyPair_continuous {a : ℝ → SpinWienerSeries} (ha : Continuous a) : Continuous (spinSmallFamilyPair a) := by
  have h : Continuous (spinSmallFamilyParameter a) := (ha.comp continuous_subtype_val).subtype_mk _
  exact (h.comp continuous_fst).prodMk continuous_snd

private theorem spinSmallHomeomorph_derivative (a : SpinSmallBeltrami) (z : ℂ) :
    HasFDerivAt (spinSmallBeltramiHomeomorph a)
      (spinWirtingerLinear (spinPlaneBeltramiDz a.1 z) (spinPlaneSynthesis a.1 z * spinPlaneBeltramiDz a.1 z)) z :=
  spinPlaneBeltramiCoordinate_hasFDerivAt (spinSmallBeltrami_norm_lt_one a) z

attribute [local irreducible] spinSmallBeltramiHomeomorph spinPlaneBeltramiDz spinPlaneSynthesis

def spinSmallFamilyOfCoefficients (μ : ℝ × ℂ → ℂ) (p : ℝ) (a : ℝ → SpinWienerSeries)
    (ha : Continuous a) (hp : a p = 0) (disk : Set ℂ) (hd : IsOpen disk) (h0 : 0∈disk)
    (hμ : ∀ t z, z∈disk → spinPlaneSynthesis (a t) z = μ (t,z)) : SpinLocalBeltramiFamily μ p where
  time := spinSmallFamilyTime a
  time_open := isOpen_lt ha.norm continuous_const
  center := by change ‖a p‖ < (1:ℝ)/8; rw [hp]; norm_num
  disk := disk
  disk_open := hd
  origin := h0
  chart t := spinSmallBeltramiHomeomorph (spinSmallFamilyParameter a t)
  dz t := spinPlaneBeltramiDz (a t.1)
  dz_ne t := spinSmallBeltramiDz_ne (spinSmallFamilyParameter a t)
  chart_joint := by
    change Continuous ((fun v : SpinSmallBeltrami × ℂ => spinSmallBeltramiHomeomorph v.1 v.2) ∘ spinSmallFamilyPair a)
    exact Continuous.comp (f:=spinSmallFamilyPair a) spinSmallBeltramiHomeomorph_joint (spinSmallFamilyPair_continuous ha)
  inv_joint := by
    change Continuous ((fun v : SpinSmallBeltrami × ℂ => (spinSmallBeltramiHomeomorph v.1).symm v.2) ∘ spinSmallFamilyPair a)
    exact Continuous.comp (f:=spinSmallFamilyPair a) spinSmallBeltramiHomeomorph_inverse_joint (spinSmallFamilyPair_continuous ha)
  dz_joint := by
    change Continuous ((fun v : SpinSmallBeltrami × ℂ => spinPlaneBeltramiDz v.1.1 v.2) ∘ spinSmallFamilyPair a)
    exact Continuous.comp (f:=spinSmallFamilyPair a) spinSmallBeltramiDz_joint (spinSmallFamilyPair_continuous ha)
  beltrami t z hz := by
    exact (hμ t.1 z hz) ▸ (spinSmallHomeomorph_derivative (spinSmallFamilyParameter a t) z)

theorem spinLocalBeltramiFamily_of_smooth {μ : ℝ × ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) {p : ℝ} (hz : ∀ z, μ (p,z) = 0) :
    Nonempty (SpinLocalBeltramiFamily μ p) := by
  let F : SpinTorusFamilyInput → ℂ := fun v => μ (v.1,spinAngleProjection v.2)
  have hF : ContDiff ℝ ∞ F := hμ.comp (contDiff_fst.prodMk (spinAngleProjection_smooth.comp contDiff_snd))
  have hp : spinSmoothFamilyCoefficients hF p = 0 := spinSmoothFamilyCoefficients_zero hF (fun x=> hz _)
  obtain ⟨d,hd,hdopen,h0⟩ := mem_nhds_iff.mp spinAngleProjection_plane
  refine ⟨spinSmallFamilyOfCoefficients μ p _ (spinSmoothFamilyCoefficients_continuous hF) hp d hdopen h0 ?_⟩
  intro t z h
  have he := congrArg (fun f : SpinWienerFunction => f (spinPlaneTorus z)) (spinSmoothFamilyCoefficients_synthesis hF t)
  unfold spinPlaneSynthesis
  change spinWienerSynthesis (spinSmoothFamilyCoefficients hF t) (spinPlaneTorus z) = μ (t,spinAngleProjection (spinTorusAngles (spinPlaneTorus z))) at he
  exact he.trans (congrArg (fun y => μ (t,y)) (hd h))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLocalBeltramiFamily_of_smooth
