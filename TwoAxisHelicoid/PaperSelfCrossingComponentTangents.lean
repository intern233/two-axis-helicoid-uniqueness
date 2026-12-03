import TwoAxisHelicoid.PaperSelfCrossingRegularComponents
import TwoAxisHelicoid.PaperIntrinsicAffineCurveVelocity

/-! The tangent lift of one smoothed component agrees, after positive rescaling, with
the old tangent arc outside the crossing, and inside it remains in the prescribed region. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private def splitBlend (a b : ℝ) (t : unitInterval) := (1-t.1)*a+t.1*b
private theorem splitBlend_mem {a b : ℝ} (h : a ≤ b) (t : unitInterval) : splitBlend a b t∈Icc a b := by
  unfold splitBlend
  constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h)]

theorem selfCrossingCurveDuration_pos {δ L : ℝ} (pos : 0<δ) (small : 8*δ<L) : 0<selfCrossingCurveDuration δ L := by
  have h : (8:ℝ)<L/δ := (lt_div_iff₀ pos).mpr small
  unfold selfCrossingCurveDuration selfCrossingExteriorDuration
  linarith

theorem selfCrossingComponent_tangent_arcs {f g k : ℝ → Y} (u w : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map))
    (δ L b : ℝ) (pos : 0<δ) (small : 8*δ<L) (shift : ∀ t,g (t+L)=f t)
    (original : ∀ t,g t=circleRealParameter u.map (t+b))
    (left : ∀ t∈Icc (-1:ℝ) 0,k t=f (δ*(t-1))) (rk : ∀ t∈Icc (-1:ℝ) 2,SmoothRegularSurfaceGerm k t)
    (eq : ∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=selfCrossingComponentTimeline g k δ L (selfCrossingCurveDuration δ L*t))
    (S : Set (SurfaceNonzeroTangent Y))
    (inside : ∀ t (ht : t∈Icc (-1:ℝ) 2),scaleNonzeroTangent 1 one_ne_zero (smoothCurveGermTangent k t (rk t ht))∈S) :
    let A := selfCrossingExteriorDuration δ L
    let T := selfCrossingCurveDuration δ L
    let K := 1/T
    let posK := one_div_pos.mpr (selfCrossingCurveDuration_pos pos small)
    let ru := fun t=> (⟨hu t,u.regular t⟩ : SmoothRegularSurfaceGerm (circleRealParameter u.map) t)
    let rw' := fun t=> (⟨hw t,w.regular t⟩ : SmoothRegularSurfaceGerm (circleRealParameter w.map) t)
    let U := scaledCurveRealTangent δ pos.ne' (circleRealParameter u.map) ru
    let V := scaledCurveRealTangent K posK.ne' (circleRealParameter w.map) rw'
    (∀ t,affineCurveSegment V 0 (A/T) t=affineCurveSegment U (2*δ+b) (L-2*δ+b) t) ∧
      range (affineCurveSegment V (A/T) 1)⊆S := by
  intro A T K kp ru rw' U V
  have tp : 0<T := selfCrossingCurveDuration_pos pos small
  have ap : 0<A := by
    have h : (8:ℝ)<L/δ := (lt_div_iff₀ pos).mpr small
    change 0<L/δ-4; linarith
  have teq : T=A+3 := rfl
  have len : δ*(A+4)=L := by unfold A selfCrossingExteriorDuration;field_simp [pos.ne'] <;> ring
  have kt : K*T=1 := one_div_mul_cancel tp.ne'
  have kdt : K*(δ*T)=δ := by rw [show K*(δ*T)=δ*(K*T) by ring,kt,mul_one]
  have frac : A/T < 1 := (div_lt_one tp).mpr (by rw [teq];linarith)
  obtain ⟨out,patch⟩ := selfCrossingComponentTimeline_pieces pos small shift left
  have outside : EqOn (circleRealParameter w.map) ((circleRealParameter u.map) ∘ (fun t : ℝ=>δ*(T*t+2)+b)) (Icc 0 (A/T)) := by
    intro z hz
    have zn := hz.1
    have za : T*z≤A := by rw [mul_comm]; exact (le_div_iff₀ tp).mp hz.2
    exact (eq z ⟨zn,hz.2.trans frac.le⟩).trans ((out _ ⟨mul_nonneg tp.le zn,za⟩).trans (original _))
  have inner : EqOn (circleRealParameter w.map) (k ∘ (fun t : ℝ=>T*t-A-1)) (Icc (A/T) 1) := by
    intro z hz
    have az : A≤T*z := by rw [mul_comm];exact (div_le_iff₀ tp).mp hz.1
    have zt : T*z≤T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 tp.le
    exact (eq z ⟨(div_nonneg ap.le tp.le).trans hz.1,hz.2⟩).trans (patch _ ⟨az,zt⟩)
  constructor
  · intro t
    let z := splitBlend 0 (A/T) t
    have cut : 0<A/T := div_pos ap tp
    have hz := splitBlend_mem cut.le t
    have d : HasDerivAt (fun t : ℝ=>δ*(T*t+2)+b) (δ*T) z := by
      simpa using ((((hasDerivAt_id z).const_mul T).add_const 2).const_mul δ).add_const b
    have same := scaled_germ_tangent_of_affine_agreement cut hz _ (δ*T) K δ kdt kp.ne' pos.ne' d (rw' z) (ru _) outside
    have tz : T*z=t.1*A := by dsimp [z,splitBlend];field_simp [tp.ne'] <;> ring
    have value : δ*(T*z+2)+b=splitBlend (2*δ+b) (L-2*δ+b) t := by
      rw [tz]; dsimp [splitBlend]; linear_combination t.1*len
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    change V z=U (splitBlend (2*δ+b) (L-2*δ+b) t)
    change V z=U (δ*(T*z+2)+b) at same
    rwa [value] at same
  · rintro _ ⟨t,rfl⟩
    rw [affineCurveSegment_apply]
    let z := splitBlend (A/T) 1 t
    have hz := splitBlend_mem frac.le t
    have az : A≤T*z := by rw [mul_comm];exact (div_le_iff₀ tp).mp hz.1
    have zt : T*z≤T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 tp.le
    have m : T*z-A-1∈Icc (-1:ℝ) 2 := ⟨by linarith,by linarith⟩
    have d : HasDerivAt (fun t : ℝ=>T*t-A-1) T z := by
      simpa using (((hasDerivAt_id z).const_mul T).sub_const A).sub_const 1
    have same := scaled_germ_tangent_of_affine_agreement frac hz _ T K 1 kt kp.ne' one_ne_zero d (rw' z) (rk _ m) inner
    change V z∈S
    change V z=_ at same
    rw [same]
    exact inside _ m

end TwoAxisHelicoid.Paper
