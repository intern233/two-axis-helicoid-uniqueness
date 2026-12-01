import TwoAxisHelicoid.PaperPositivePitchTube

/-! Definition-Lemma 4.1(3), including both signs of nonzero pitch.
The target is the actual Euclidean distance tube, with smooth inverse. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real Set Metric
open scoped ContDiff Pointwise

def paperPitchReflectionLinear : E3 ≃L[ℝ] E3 :=
  ({ toFun := helicoidPitchReflection
     invFun := helicoidPitchReflection
     left_inv x := by apply PiLp.ext;intro j;fin_cases j <;> simp [helicoidPitchReflection]
     right_inv x := by apply PiLp.ext;intro j;fin_cases j <;> simp [helicoidPitchReflection]
     map_add' x y := by apply PiLp.ext;intro j;fin_cases j <;> simp [helicoidPitchReflection,add_comm]
     map_smul' c x := by apply PiLp.ext;intro j;fin_cases j <;> simp [helicoidPitchReflection] } :
     E3 ≃ₗ[ℝ] E3).toContinuousLinearEquiv

theorem paperPitchReflection_isometry : Isometry paperPitchReflectionLinear := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  change (x 0-y 0)^2+(-x 1- -y 1)^2+(x 2-y 2)^2=
    (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2
  ring

theorem helicoidNormal_pitch_reflection (p r θ : ℝ) :
    paperPitchReflectionLinear (helicoidNormal p (r,θ))=helicoidNormal (-p) (r,-θ) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [paperPitchReflectionLinear,helicoidPitchReflection,helicoidNormal]

def paperTubeParameterReflect : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  ({ toFun q := ((q.1.1,-q.1.2),q.2)
     invFun q := ((q.1.1,-q.1.2),q.2)
     left_inv q := by simp
     right_inv q := by simp
     map_add' q v := by ext <;> simp [add_comm]
     map_smul' a q := by ext <;> simp } :
     ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ)).toContinuousLinearEquiv

def paperNegativePitchTube (c : ℝ) (hc : 0<c) : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) E3 :=
  (((paperPositivePitchTube c hc).symm.transHomeomorph paperTubeParameterReflect.toHomeomorph).symm).transHomeomorph paperPitchReflectionLinear.toHomeomorph

theorem paperNegativePitchTube_source (c : ℝ) (hc : 0<c) :
    (paperNegativePitchTube c hc).source={q | |q.2|<c} := by
  ext q
  change paperTubeParameterReflect.symm q∈(paperPositivePitchTube c hc).source ↔ _
  rw [paperPositivePitchTube_source]
  rfl

theorem paperPitchReflection_infDist (c : ℝ) (x : E3) :
    infDist (paperPitchReflectionLinear x) (helicoidSurface (-c))=
      infDist x (helicoidSurface c) := by
  rw [← helicoidSurface_pitch_reflection]
  exact Metric.infDist_image paperPitchReflection_isometry

theorem paperNegativePitchTube_target (c : ℝ) (hc : 0<c) :
    (paperNegativePitchTube c hc).target={x | infDist x (helicoidSurface (-c))<c} := by
  ext x
  change paperPitchReflectionLinear.symm x∈(paperPositivePitchTube c hc).target ↔ _
  rw [paperPositivePitchTube_target]
  change infDist (paperPitchReflectionLinear x) (helicoidSurface c)<c ↔ _
  have h := paperPitchReflection_infDist (-c) x
  rw [neg_neg] at h
  rw [h]
  rfl

theorem paperNegativePitchTube_apply (c : ℝ) (hc : 0<c) (q : (ℝ × ℝ) × ℝ) :
    paperNegativePitchTube c hc q=helicoidMap (-c) q.1+q.2 • helicoidNormal (-c) q.1 := by
  change paperPitchReflectionLinear (paperPositivePitchTube c hc ((q.1.1,-q.1.2),q.2))=_
  rw [paperPositivePitchTube_apply,map_add,map_smul,helicoidNormal_pitch_reflection,neg_neg]
  have hh := helicoidMap_pitch_reflection c q.1.1 (-q.1.2)
  rw [neg_neg] at hh
  change helicoidPitchReflection (helicoidMap c (q.1.1,-q.1.2))+_=_
  rw [hh]

theorem paperNegativePitchTube_contDiff (c : ℝ) (hc : 0<c) :
    ContDiff ℝ ∞ (paperNegativePitchTube c hc) :=
  paperPitchReflectionLinear.contDiff.comp
    ((paperPositivePitchTube_contDiff c hc).comp paperTubeParameterReflect.symm.contDiff)

theorem paperNegativePitchTube_inverse_contDiffAt (c : ℝ) (hc : 0<c) {x : E3}
    (hx : x∈(paperNegativePitchTube c hc).target) :
    ContDiffAt ℝ ∞ (paperNegativePitchTube c hc).symm x :=
  paperTubeParameterReflect.contDiff.contDiffAt.comp x
    ((paperPositivePitchTube_inverse_contDiffAt c hc hx).comp x
      paperPitchReflectionLinear.symm.contDiff.contDiffAt)

theorem paperNegativePitchTube_infDist (c : ℝ) (hc : 0<c) {q : (ℝ × ℝ) × ℝ}
    (hq : |q.2|<c) :
    infDist (helicoidMap (-c) q.1+q.2 • helicoidNormal (-c) q.1) (helicoidSurface (-c))=|q.2| := by
  rw [← paperNegativePitchTube_apply c hc]
  change infDist (paperPitchReflectionLinear
    (paperPositivePitchTube c hc ((q.1.1,-q.1.2),q.2))) (helicoidSurface (-c))=_
  rw [paperPitchReflection_infDist,paperPositivePitchTube_apply]
  exact paperPositivePitchTube_infDist c hc (q:=((q.1.1,-q.1.2),q.2)) hq

/-- Literal global smooth normal-tube statement for every allowed signed pitch. -/
theorem paper_signed_pitch_normal_tube {p : ℝ} (hp : p≠0) :
    ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) E3,
      e.source={q | |q.2|< |p|} ∧
      e.target={x | infDist x (helicoidSurface p)< |p|} ∧
      (∀ q,e q=helicoidMap p q.1+q.2 • helicoidNormal p q.1) ∧
      ContDiff ℝ ∞ e ∧ (∀ x∈e.target,ContDiffAt ℝ ∞ e.symm x) ∧
      ∀ q : (ℝ × ℝ) × ℝ,|q.2|< |p| →
        infDist (helicoidMap p q.1+q.2 • helicoidNormal p q.1) (helicoidSurface p)=|q.2| := by
  rcases lt_or_gt_of_ne hp with hn | hpos
  · refine ⟨paperNegativePitchTube (-p) (neg_pos.mpr hn),?_,?_,?_,
      paperNegativePitchTube_contDiff (-p) (neg_pos.mpr hn),?_,?_⟩
    · simpa only [abs_of_neg hn] using paperNegativePitchTube_source (-p) (neg_pos.mpr hn)
    · simpa only [neg_neg,abs_of_neg hn] using paperNegativePitchTube_target (-p) (neg_pos.mpr hn)
    · intro q
      simpa only [neg_neg] using paperNegativePitchTube_apply (-p) (neg_pos.mpr hn) q
    · intro x hx
      exact paperNegativePitchTube_inverse_contDiffAt (-p) (neg_pos.mpr hn) hx
    · intro q hq
      simpa only [neg_neg] using paperNegativePitchTube_infDist (-p) (neg_pos.mpr hn)
        (q:=q) (by simpa only [abs_of_neg hn] using hq)
  · refine ⟨paperPositivePitchTube p hpos,?_,?_,paperPositivePitchTube_apply p hpos,
      paperPositivePitchTube_contDiff p hpos,?_,?_⟩
    · simpa only [abs_of_pos hpos] using paperPositivePitchTube_source p hpos
    · simpa only [abs_of_pos hpos] using paperPositivePitchTube_target p hpos
    · intro x hx
      exact paperPositivePitchTube_inverse_contDiffAt p hpos hx
    · intro q hq
      exact paperPositivePitchTube_infDist p hpos (by simpa only [abs_of_pos hpos] using hq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_signed_pitch_normal_tube
