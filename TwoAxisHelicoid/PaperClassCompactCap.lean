import TwoAxisHelicoid.PaperCertifiedCompactCap

/-! The complete geometric conclusion of Lemma 8.6. The compact smooth
surface is the image of an actual smooth embedding of a compact torus.
The comparison map is on the one-point compactification of the actual
subset M, and is the identity on every point of the prescribed ball.

This proof transports the explicit cap by the already established class-C
classification. It proves the statement without changing the manuscript,
but is not a transcription of the manuscript's order of proof. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000

theorem classC_has_smooth_compact_cap_parametrization {M : Set E3} (hM : InClassC M) :
    ∃ X : PuncturedPeriodTorus certifiedPeriodPair → E3,
      IsClosedEmbedding X ∧ range X=M ∧ HasSmoothCompactCaps X := by
  obtain ⟨c,U,hc,himage⟩ := classC_similar model_in_classC hM
  let A : E3 ≃ₜ E3 := U.toHomeomorph.trans (Homeomorph.smulOfNeZero c hc.ne')
  have hU : ContDiff ℝ ∞ U := U.toRealAffineIsometryEquiv.toAffineIsometry.toContinuousAffineMap.contDiff
  have hUi : ContDiff ℝ ∞ U.symm := U.symm.toRealAffineIsometryEquiv.toAffineIsometry.toContinuousAffineMap.contDiff
  have hA : ContDiff ℝ ∞ A := hU.const_smul c
  have hAi : ContDiff ℝ ∞ A.symm := hUi.comp (contDiff_id.const_smul c⁻¹)
  refine ⟨A ∘ certifiedTorusImmersion,A.isClosedEmbedding.comp manuscript_theorem_one_one.2.2.1,?_,
    certifiedTorusImmersion_smooth_compact_caps.ambient A hA hAi⟩
  rw [range_comp]
  exact himage.symm

/-- Lemma 8.6, with the smooth compact embedded surface exhibited as the
image of a genuine smooth immersion and topological embedding of a torus.
The compact set may even be any compact ambient set. -/
theorem classC_smooth_compact_cap {M Q : Set E3} (hM : InClassC M) (hQ : IsCompact Q) :
    ∃ (r : ℝ) (F : PeriodTorus certifiedPeriodPair → E3)
      (cs : ChartedSpace (ℝ×ℝ) (PeriodTorus certifiedPeriodPair)),letI:=cs
      0<r ∧ Q⊆Metric.ball 0 r ∧
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (PeriodTorus certifiedPeriodPair) ∧
      IsClosedEmbedding F ∧ ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) ∞ F ∧
      (∀ x,Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) F x)) ∧
      IsCompact (range F) ∧
      range F ∩ Metric.ball 0 r=M ∩ Metric.ball 0 r ∧
      ∃ φ : OnePoint M ≃ₜ range F,
        (∀ x : M,x.1∈Metric.ball 0 r → (φ (x : OnePoint M)).1=x.1) ∧
        Nonempty (PeriodTorus certifiedPeriodPair ≃ₜ range F) := by
  let L := certifiedPeriodPair
  let _ : CompactSpace (PeriodTorus L) := periodTorus_compactSpace L
  let _ : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  obtain ⟨X,hX,hrange,hcap⟩ := classC_has_smooth_compact_cap_parametrization hM
  obtain ⟨b,hb⟩ := hQ.isBounded.exists_norm_le
  let r := |b|+1
  have hr : 0<r := by dsimp [r];positivity
  have hQB : Q⊆Metric.ball 0 r := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    have h := hb x hx
    dsimp [r]
    linarith [le_abs_self b]
  have hBK : Metric.ball (0 : E3) r⊆Metric.closedBall 0 r := Metric.ball_subset_closedBall
  obtain ⟨F,cs,hm,he,hs,hi,hK,hfix,_⟩ := hcap (Metric.closedBall 0 r) (isCompact_closedBall 0 r)
  let _ := cs
  let _ := hm
  have hball : range F ∩ Metric.ball 0 r=M ∩ Metric.ball 0 r := by
    rw [← hrange]
    ext y
    constructor
    · intro hy
      exact ⟨((Set.ext_iff.mp hK y).mp ⟨hy.1,hBK hy.2⟩).1,hy.2⟩
    · intro hy
      exact ⟨((Set.ext_iff.mp hK y).mpr ⟨hy.1,hBK hy.2⟩).1,hy.2⟩
  let e : PuncturedPeriodTorus L ≃ₜ M :=
    hX.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let f : PeriodTorus L ≃ₜ range F := he.isEmbedding.toHomeomorph
  let φ : OnePoint M ≃ₜ range F :=
    e.symm.onePointCongr.trans ((punctureCompactification (0 : PeriodTorus L)).trans f)
  refine ⟨r,F,cs,hr,hQB,hm,he,hs,hi,isCompact_range he.continuous,hball,φ,?_,⟨f⟩⟩
  intro x hx
  have heq : X (e.symm x)=x.1 := by
    exact congrArg Subtype.val (e.apply_symm_apply x)
  change F (e.symm x).1=x.1
  rw [hfix (e.symm x) (by rw [heq];exact hBK hx),heq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.classC_has_smooth_compact_cap_parametrization
#print axioms TwoAxisHelicoid.Paper.classC_smooth_compact_cap
