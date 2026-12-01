import TwoAxisHelicoid.HelicoidCapNormalization
import TwoAxisHelicoid.PuncturedCapMap

/-! Capping preserves an entire actual Euclidean ball, including absence
of new cap points inside that ball. Fixing a compact parameter core alone
would not assert this stronger statement of Lemma 8.6. -/

noncomputable section
namespace TwoAxisHelicoid
open Real Set Metric
open scoped ContDiff
set_option maxHeartbeats 1200000

def capEuclideanBall (r : ℝ) : Set HelicoidTubeCoordinates := {y | ambientRadiusSq y<r^2}
def capEuclideanClosedBall (r : ℝ) : Set HelicoidTubeCoordinates := {y | ambientRadiusSq y≤r^2}

theorem capEuclideanClosedBall_isCompact {r : ℝ} (hr : 0≤r) : IsCompact (capEuclideanClosedBall r) := by
  apply (isCompact_closedBall (0 : HelicoidTubeCoordinates) r).of_isClosed_subset
    (isClosed_le ambientRadiusSq_continuous continuous_const)
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  have hs := (ambient_norm_sq_le_radius y).trans hy
  exact (sq_le_sq₀ (norm_nonneg y) hr).mp hs

theorem HasHelicoidC1End.cap_normalization_preserving_ball
    {M : Type*} [TopologicalSpace M] [T2Space M] {X : M → HelicoidTubeCoordinates}
    (hEnd : HasHelicoidC1End X) (hX : IsProperMap X) {r : ℝ} (hr : 0<r) :
    ∃ (D : HelicoidTubeCoordinates ≃ₜ HelicoidTubeCoordinates) (R : ℝ),
      0<R ∧ r≤R ∧ ContDiff ℝ (∞ : WithTop ℕ∞) D ∧ ContDiff ℝ (∞ : WithTop ℕ∞) D.symm ∧
      (∀ y, D y∈capEuclideanBall r ↔ y∈capEuclideanBall r) ∧
      ∀ y, R^2<ambientRadiusSq y → (y∈range (D.symm ∘ X) ↔ y.1.2=0) := by
  obtain ⟨Ψ,hΨ,hfixed,hExact⟩ :=
    hEnd.exists_smooth_ambient_straightening hX (capEuclideanClosedBall_isCompact hr.le)
  let ψ := Ψ ⟨1,by norm_num⟩
  have hfix (y : HelicoidTubeCoordinates) (hy : y∈capEuclideanClosedBall r) : ψ y=y :=
    hfixed ⟨1,by norm_num⟩ y hy
  have hfixi (y : HelicoidTubeCoordinates) (hy : y∈capEuclideanClosedBall r) : ψ.symm y=y := by
    exact ψ.injective ((ψ.apply_symm_apply y).trans (hfix y hy).symm)
  obtain ⟨R₀,hR₀,hplane⟩ := hExact.untwisted_plane_exterior (ψ.symm.continuous.comp hX.continuous)
  let D := helicoidTubeRotation.trans ψ
  let R := R₀+r+1
  refine ⟨D,R,by dsimp [R];positivity,by dsimp [R];linarith,?_,?_,?_,?_⟩
  · exact (hΨ.smooth ⟨1,by norm_num⟩).1.comp helicoidTubeRotation_contDiff
  · exact helicoidTubeRotation_symm_contDiff.comp (hΨ.smooth ⟨1,by norm_num⟩).2
  · intro y
    constructor
    · intro hy
      have hiy := hfixi (D y) (show ambientRadiusSq (D y)≤r^2 from (show ambientRadiusSq (D y)<r^2 from hy).le)
      have he : helicoidTubeRotation y=D y := by
        change ψ.symm (ψ (helicoidTubeRotation y))=D y at hiy
        rwa [ψ.symm_apply_apply] at hiy
      change ambientRadiusSq y<r^2
      rw [← helicoidTubeRotation_radius y,he]
      exact hy
    · intro hy
      have hrot : helicoidTubeRotation y∈capEuclideanClosedBall r := by
        change ambientRadiusSq (helicoidTubeRotation y)≤r^2
        rw [helicoidTubeRotation_radius]
        exact hy.le
      change ambientRadiusSq (ψ (helicoidTubeRotation y))<r^2
      rw [hfix _ hrot,helicoidTubeRotation_radius]
      exact hy
  · exact hplane R (by dsimp [R];linarith)

/-- The explicit planar cap has precisely the original intersection with
any smaller core ball; the returned point is literally unchanged. -/
theorem ambientPlaneCap_in_ball_iff {A H R r : ℝ} {S : Set HelicoidTubeCoordinates}
    (hR : 0<R) (hr : 0≤r) (hrR : r≤R) (hA1 : 1≤A) (hAR : 4*R^2≤A) (hH : 4*R≤H)
    (hflat : ∀ y∈S, R^2<ambientRadiusSq y → y.1.2=0)
    {y : HelicoidTubeCoordinates} (hy : y∈S) :
    ambientPlaneCap A H y∈capEuclideanBall r ↔ y∈capEuclideanBall r := by
  by_cases hq : y.1.1^2+y.2^2≤A
  · rw [ambientPlaneCap_fixes hq]
  · have hc := (ambientPlaneCap_far_point hR hA1 hAR hH hflat hy (lt_of_not_ge hq)).2.1
    have hs : r^2≤R^2 := (sq_le_sq₀ hr hR.le).mpr hrR
    have hybig : r^2<ambientRadiusSq y := by
      dsimp [ambientRadiusSq]
      nlinarith [sq_nonneg y.1.2,sq_nonneg R]
    exact iff_of_false (not_lt_of_ge (hs.trans hc.le)) (not_lt_of_ge hybig.le)

theorem puncturedCapMap_in_ball_iff
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {p : M} {X : {q : M // q≠p} → HelicoidTubeCoordinates} {A H R r : ℝ}
    (hR : 0<R) (hr : 0≤r) (hrR : r≤R) (hA1 : 1≤A) (hAR : 4*R^2≤A) (hH : 4*R≤H)
    (hflat : ∀ y∈range X, R^2<ambientRadiusSq y → y.1.2=0) (q : M) :
    puncturedCapMap p A H X q∈capEuclideanBall r ↔
      ∃ hq : q≠p, X ⟨q,hq⟩∈capEuclideanBall r := by
  by_cases hq : q=p
  · subst q
    rw [puncturedCapMap_at_puncture]
    have hn : planeCapNorth H∉capEuclideanBall r := by
      change ¬ (ambientRadiusSq (planeCapNorth H)<r^2)
      dsimp [ambientRadiusSq,planeCapNorth]
      nlinarith
    simp only [hn,false_iff,not_exists]
    intro h
    exact (h rfl).elim
  · rw [show q=(⟨q,hq⟩ : {q : M // q≠p}).1 from rfl,puncturedCapMap_on_punctured,
      ambientPlaneCap_in_ball_iff hR hr hrR hA1 hAR hH hflat (mem_range_self _)]
    exact ⟨fun h => ⟨hq,h⟩,fun ⟨_,h⟩ => h⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.HasHelicoidC1End.cap_normalization_preserving_ball
#print axioms TwoAxisHelicoid.puncturedCapMap_in_ball_iff
