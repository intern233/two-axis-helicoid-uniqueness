import TwoAxisHelicoid.TubeDistanceSigned
import TwoAxisHelicoid.TubeTransition
import TwoAxisHelicoid.TubeCompositeBarrier
import Mathlib.Analysis.Normed.Module.Convex

/-!
The product barrier of a region of a ball bounded by a closed set `S`.

`δ = ψ(d/ℓ)·ψ(f/ℓ)` on `Ω`, zero off `Ω`, where `d = infDist · S`,
`f = (R² - ‖y - x₀‖²)/(2R)` and `ψ = Real.smoothTransition`. When the
`ℓ`-collar of `S` in `Ω` stays `2ℓ` away from the sphere, every point of the
collar `{0 < δ < 1}` lies in exactly one of the two collars; there `δ` is a
profile of `d` or of `f`, which gives the collar and mean-convexity
conditions. The flat level `{δ = 1}` is quartically flat, and it contains
every point of `Ω` at distance `≥ 2ℓ` from `S` and from the sphere.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The profile `s ↦ ψ(s/ℓ)`. -/
def tubeProfile (ℓ s : ℝ) : ℝ := Real.smoothTransition (s/ℓ)

theorem tubeProfile_contDiff (ℓ : ℝ) : ContDiff ℝ ∞ (tubeProfile ℓ) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const ℓ)

theorem tubeProfile_deriv_pos {ℓ s : ℝ} (hℓ : 0<ℓ) (h0 : 0<s) (h1 : s<ℓ) :
    0<deriv (tubeProfile ℓ) s := by
  have hψ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s/ℓ)) (s/ℓ) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (s/ℓ)).hasDerivAt
  have h := hψ.comp s ((hasDerivAt_id s).div_const ℓ)
  have eq : deriv (tubeProfile ℓ) s=deriv Real.smoothTransition (s/ℓ)*(1/ℓ) := h.deriv
  rw [eq]
  have : 0<deriv Real.smoothTransition (s/ℓ) :=
    tube_smoothTransition_deriv_pos (div_pos h0 hℓ) ((div_lt_one hℓ).2 h1)
  positivity

theorem tubeProfile_nonneg (ℓ s : ℝ) : 0≤tubeProfile ℓ s := Real.smoothTransition.nonneg _

theorem tubeProfile_le_one (ℓ s : ℝ) : tubeProfile ℓ s≤1 := Real.smoothTransition.le_one _

theorem tubeProfile_of_nonpos {ℓ s : ℝ} (hℓ : 0<ℓ) (hs : s≤0) : tubeProfile ℓ s=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hℓ.le)

theorem tubeProfile_of_ge {ℓ s : ℝ} (hℓ : 0<ℓ) (hs : ℓ≤s) : tubeProfile ℓ s=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hℓ).2 hs)

theorem tubeProfile_pos_iff {ℓ s : ℝ} (hℓ : 0<ℓ) : 0<tubeProfile ℓ s ↔ 0<s := by
  constructor
  · intro h
    by_contra hs
    rw [tubeProfile_of_nonpos hℓ (not_lt.mp hs)] at h
    exact lt_irrefl _ h
  · intro h
    exact Real.smoothTransition.pos_of_pos (div_pos h hℓ)

theorem tubeProfile_lt_one {ℓ s : ℝ} (hℓ : 0<ℓ) (h : tubeProfile ℓ s<1) : s<ℓ := by
  by_contra hs
  rw [tubeProfile_of_ge hℓ (not_lt.mp hs)] at h
  exact lt_irrefl _ h

theorem tubeProfile_lt_one_of_lt {ℓ s : ℝ} (hℓ : 0<ℓ) (h : s<ℓ) : tubeProfile ℓ s<1 :=
  Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hℓ).2 h)

theorem tubeProfile_monotone {ℓ : ℝ} (hℓ : 0<ℓ) : Monotone (tubeProfile ℓ) := fun _ _ hab =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hℓ.le)

theorem tubeProfile_quartic {ℓ t : ℝ} (hℓ : 0<ℓ) (h0 : 0≤t) (h1 : t≤ℓ/2) :
    1-200*(t/ℓ)^4≤tubeProfile ℓ (ℓ-t) := by
  have e : (ℓ-t)/ℓ=1-t/ℓ := by field_simp
  unfold tubeProfile
  rw [e]
  exact tube_smoothTransition_quartic (div_nonneg h0 hℓ.le)
    ((div_le_iff₀ hℓ).2 (by linarith))

open Classical in
/-- The inner factor: the profile of the distance on `Ω`, zero elsewhere. -/
def tubeInnerFactor (Ω S : Set 𝔼) (ℓ : ℝ) (y : 𝔼) : ℝ :=
  if y∈Ω then tubeProfile ℓ (infDist y S) else 0

/-- The quadratic ball function. -/
def tubeBallFunction (x₀ : 𝔼) (R : ℝ) (y : 𝔼) : ℝ := (R^2-‖y-x₀‖^2)/(2*R)

/-- The outer factor: the profile of the ball function. -/
def tubeBallFactor (x₀ : 𝔼) (R ℓ : ℝ) (y : 𝔼) : ℝ := tubeProfile ℓ (tubeBallFunction x₀ R y)

/-- The product barrier of the region. -/
def tubeBarrier (Ω S : Set 𝔼) (x₀ : 𝔼) (R ℓ : ℝ) (y : 𝔼) : ℝ :=
  tubeInnerFactor Ω S ℓ y*tubeBallFactor x₀ R ℓ y

theorem tubeInnerFactor_nonneg (Ω S : Set 𝔼) (ℓ : ℝ) (y : 𝔼) : 0≤tubeInnerFactor Ω S ℓ y := by
  unfold tubeInnerFactor
  split_ifs
  · exact tubeProfile_nonneg _ _
  · exact le_rfl

theorem tubeInnerFactor_le_one (Ω S : Set 𝔼) (ℓ : ℝ) (y : 𝔼) : tubeInnerFactor Ω S ℓ y≤1 := by
  unfold tubeInnerFactor
  split_ifs
  · exact tubeProfile_le_one _ _
  · exact zero_le_one

theorem tubeInnerFactor_of_mem {Ω S : Set 𝔼} {ℓ : ℝ} {y : 𝔼} (h : y∈Ω) :
    tubeInnerFactor Ω S ℓ y=tubeProfile ℓ (infDist y S) := by
  simp [tubeInnerFactor,h]

theorem tubeInnerFactor_of_not_mem {Ω S : Set 𝔼} {ℓ : ℝ} {y : 𝔼} (h : y∉Ω) :
    tubeInnerFactor Ω S ℓ y=0 := by
  simp [tubeInnerFactor,h]

theorem tubeBallFunction_contDiff (x₀ : 𝔼) (R : ℝ) : ContDiff ℝ ∞ (tubeBallFunction x₀ R) :=
  tube_ball_function_contDiff x₀ R

theorem tubeBallFactor_contDiff (x₀ : 𝔼) (R ℓ : ℝ) : ContDiff ℝ ∞ (tubeBallFactor x₀ R ℓ) :=
  (tubeProfile_contDiff ℓ).comp (tubeBallFunction_contDiff x₀ R)

theorem tubeBallFunction_pos_iff {x₀ : 𝔼} {R : ℝ} (hR : 0<R) {y : 𝔼} :
    0<tubeBallFunction x₀ R y ↔ ‖y-x₀‖<R := by
  unfold tubeBallFunction
  rw [div_pos_iff_of_pos_right (by positivity),sub_pos]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith [norm_nonneg (y-x₀)]
  · intro h
    nlinarith [norm_nonneg (y-x₀)]

/-- The ball function controls the distance to the sphere from below. -/
theorem tubeBallFunction_ge_half {x₀ : 𝔼} {R : ℝ} (hR : 0<R) {y : 𝔼} (hy : ‖y-x₀‖≤R) :
    (R-‖y-x₀‖)/2≤tubeBallFunction x₀ R y := by
  unfold tubeBallFunction
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (y-x₀)]

/-- The ball function is large away from the sphere. -/
theorem tubeBallFunction_gt {x₀ : 𝔼} {R ℓ : ℝ} (hℓ : 0<ℓ) (hℓR : ℓ<R/2) {y : 𝔼}
    (hy : 2*ℓ≤R-‖y-x₀‖) : ℓ<tubeBallFunction x₀ R y := by
  have hR : 0<R := by linarith
  unfold tubeBallFunction
  rw [lt_div_iff₀ (by positivity)]
  have h0 := norm_nonneg (y-x₀)
  nlinarith

theorem tubeBallFunction_self (x₀ : 𝔼) {R : ℝ} (hR : 0<R) : tubeBallFunction x₀ R x₀=R/2 := by
  unfold tubeBallFunction
  rw [sub_self,norm_zero]
  field_simp
  ring

/-- Perturbation bound for the ball function. -/
theorem tubeBallFunction_sub {x₀ : 𝔼} {R : ℝ} (hR : 0<R) {x w : 𝔼} (hx : ‖x-x₀‖≤R)
    (hw : ‖w‖≤R) : tubeBallFunction x₀ R x-2*‖w‖≤tubeBallFunction x₀ R (x+w) := by
  unfold tubeBallFunction
  have tri : ‖x+w-x₀‖≤‖x-x₀‖+‖w‖ := by
    have : x+w-x₀=(x-x₀)+w := by abel
    rw [this]
    exact norm_add_le _ _
  have sq : ‖x+w-x₀‖^2≤(‖x-x₀‖+‖w‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) tri 2
  rw [div_sub' (by positivity),div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [norm_nonneg (x-x₀),norm_nonneg w]

/-- A preconnected subset of the region's ambient set lies in `Ω` or misses it. -/
theorem tube_region_trichotomy {Ω A : Set 𝔼} (hΩ : IsOpen Ω) (clopen : IsOpen (A \ Ω))
    {T : Set 𝔼} (hT : IsPreconnected T) (hTA : T⊆A) : T⊆Ω ∨ T∩Ω=∅ := by
  rcases hT.subset_or_subset hΩ clopen disjoint_sdiff_right
    (fun y hy => by
      by_cases h : y∈Ω
      · exact Or.inl h
      · exact Or.inr ⟨hTA hy,h⟩) with h|h
  · exact Or.inl h
  · right
    ext y
    constructor
    · rintro ⟨h1,h2⟩
      exact ((h h1).2 h2).elim
    · intro h
      exact h.elim

/-- Barrier conditions transfer along a local equality. -/
theorem tube_barrier_transfer {δ h : 𝔼 → ℝ} {x : 𝔼} (eq : δ=ᶠ[𝓝 x] h)
    (H : fderiv ℝ h x≠0 ∧ ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → fderiv ℝ h x w₁=0 →
      fderiv ℝ h x w₂=0 → fderiv ℝ (fderiv ℝ h) x w₁ w₁+fderiv ℝ (fderiv ℝ h) x w₂ w₂≤0) :
    fderiv ℝ δ x≠0 ∧ ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → fderiv ℝ δ x w₁=0 →
      fderiv ℝ δ x w₂=0 → fderiv ℝ (fderiv ℝ δ) x w₁ w₁+fderiv ℝ (fderiv ℝ δ) x w₂ w₂≤0 := by
  have e2 : fderiv ℝ δ=ᶠ[𝓝 x] fderiv ℝ h := by
    filter_upwards [eq.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq
  rw [eq.fderiv_eq,e2.fderiv_eq]
  exact H

variable {S Ω : Set 𝔼} {x₀ : 𝔼} {R ℓ : ℝ}

theorem tubeBarrier_nonneg (x : 𝔼) : 0≤tubeBarrier Ω S x₀ R ℓ x :=
  mul_nonneg (tubeInnerFactor_nonneg _ _ _ _) (tubeProfile_nonneg _ _)

theorem tubeBarrier_le_one (x : 𝔼) : tubeBarrier Ω S x₀ R ℓ x≤1 := by
  have h1 := tubeInnerFactor_le_one Ω S ℓ x
  have h2 := tubeProfile_le_one ℓ (tubeBallFunction x₀ R x)
  have h3 := tubeInnerFactor_nonneg Ω S ℓ x
  unfold tubeBarrier tubeBallFactor
  nlinarith

theorem tubeBarrier_pos (hR : 0<R) (hℓ : 0<ℓ) {x : 𝔼} (h : 0<tubeBarrier Ω S x₀ R ℓ x) :
    x∈Ω ∧ ‖x-x₀‖<R ∧ 0< infDist x S := by
  unfold tubeBarrier at h
  have h1 := tubeInnerFactor_nonneg Ω S ℓ x
  have h2 := tubeProfile_nonneg ℓ (tubeBallFunction x₀ R x)
  have p1 : 0<tubeInnerFactor Ω S ℓ x := by
    rcases h1.lt_or_eq with h1|h1
    · exact h1
    · rw [← h1,zero_mul] at h
      exact (lt_irrefl _ h).elim
  have p2 : 0<tubeBallFactor x₀ R ℓ x := by
    rcases h2.lt_or_eq with h2|h2
    · exact h2
    · unfold tubeBallFactor at h
      rw [← h2,mul_zero] at h
      exact (lt_irrefl _ h).elim
  have hx : x∈Ω := by
    by_contra hx
    rw [tubeInnerFactor_of_not_mem hx] at p1
    exact lt_irrefl _ p1
  rw [tubeInnerFactor_of_mem hx,tubeProfile_pos_iff hℓ] at p1
  unfold tubeBallFactor at p2
  rw [tubeProfile_pos_iff hℓ,tubeBallFunction_pos_iff hR] at p2
  exact ⟨hx,p2,p1⟩

theorem tubeBarrier_support (hR : 0<R) (hℓ : 0<ℓ) :
    {x | 0<tubeBarrier Ω S x₀ R ℓ x}⊆Ω∩ball x₀ R := fun x hx => by
  obtain ⟨h1,h2,_⟩ := tubeBarrier_pos hR hℓ hx
  exact ⟨h1,by rw [mem_ball,dist_eq_norm]; exact h2⟩

theorem tubeBarrier_compact (hR : 0<R) (hℓ : 0<ℓ) :
    IsCompact (closure {x | 0<tubeBarrier Ω S x₀ R ℓ x}) := by
  apply (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact ball_subset_closedBall (tubeBarrier_support (Ω := Ω) (S := S) hR hℓ hx).2

/-- Points far from the surface and from the sphere lie in the flat core. -/
theorem tubeBarrier_core (hℓ : 0<ℓ) (hℓR : ℓ<R/2) {x : 𝔼} (hx : x∈Ω)
    (hd : 2*ℓ≤ infDist x S) (hb : 2*ℓ≤R-‖x-x₀‖) : tubeBarrier Ω S x₀ R ℓ x=1 := by
  unfold tubeBarrier tubeBallFactor
  rw [tubeInnerFactor_of_mem hx,tubeProfile_of_ge hℓ (by linarith),
    tubeProfile_of_ge hℓ (tubeBallFunction_gt hℓ hℓR hb).le,one_mul]

/-- Quartic flatness of the barrier at its flat level. -/
theorem tubeBarrier_flat (hℓ : 0<ℓ) (hℓR : ℓ<R/2) (hΩ : IsOpen Ω)
    (clopen : IsOpen ((ball x₀ R \ S) \ Ω)) :
    ∃ C ρ : ℝ,0<ρ ∧ ∀ x : 𝔼,tubeBarrier Ω S x₀ R ℓ x=1 → ∀ w : 𝔼,‖w‖≤ρ →
      1-C*‖w‖^4≤tubeBarrier Ω S x₀ R ℓ (x+w) := by
  have hR : 0<R := by linarith
  refine ⟨3400/ℓ^4,ℓ/4,by positivity,?_⟩
  intro x hx w hw
  have a1 := tubeInnerFactor_le_one Ω S ℓ x
  have a0 := tubeInnerFactor_nonneg Ω S ℓ x
  have b1 := tubeProfile_le_one ℓ (tubeBallFunction x₀ R x)
  have b0 := tubeProfile_nonneg ℓ (tubeBallFunction x₀ R x)
  unfold tubeBarrier tubeBallFactor at hx
  have inner1 : tubeInnerFactor Ω S ℓ x=1 := by nlinarith
  have ball1 : tubeProfile ℓ (tubeBallFunction x₀ R x)=1 := by nlinarith
  have xΩ : x∈Ω := by
    by_contra h
    rw [tubeInnerFactor_of_not_mem h] at inner1
    exact zero_ne_one inner1
  rw [tubeInnerFactor_of_mem xΩ] at inner1
  have dx : ℓ≤ infDist x S := by
    by_contra h
    push Not at h
    have := tubeProfile_lt_one_of_lt hℓ h
    linarith
  have fx : ℓ≤tubeBallFunction x₀ R x := by
    by_contra h
    push Not at h
    have := tubeProfile_lt_one_of_lt hℓ h
    linarith
  have xB : ‖x-x₀‖<R := (tubeBallFunction_pos_iff hR).1 (lt_of_lt_of_le hℓ fx)
  have farSphere : ℓ≤R-‖x-x₀‖ := by
    have h := fx
    unfold tubeBallFunction at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg (x-x₀)]
  -- the ball of radius ℓ around x lies in Ω
  have sub : ball x ℓ⊆Ω := by
    have inA : ball x ℓ⊆ball x₀ R \ S := by
      intro y hy
      rw [mem_ball] at hy
      refine ⟨?_,fun hyS => ?_⟩
      · rw [mem_ball,dist_eq_norm]
        have : ‖y-x₀‖≤‖y-x‖+‖x-x₀‖ := by
          have e : y-x₀=(y-x)+(x-x₀) := by abel
          rw [e]
          exact norm_add_le _ _
        rw [dist_eq_norm] at hy
        linarith
      · have := infDist_le_dist_of_mem (x := x) hyS
        rw [dist_comm] at this
        linarith
    rcases tube_region_trichotomy hΩ clopen ((convex_ball x ℓ).isPreconnected) inA with h|h
    · exact h
    · exact ((Set.eq_empty_iff_forall_notMem.mp h) x ⟨mem_ball_self hℓ,xΩ⟩).elim
  have wsmall : ‖w‖<ℓ := by linarith
  have mem : x+w∈Ω := sub (by rw [mem_ball,dist_comm,dist_self_add_right]; exact wsmall)
  have d1 : ℓ-‖w‖≤ infDist (x+w) S := by
    have := infDist_le_infDist_add_dist (x := x) (y := x+w) (s := S)
    rw [dist_self_add_right] at this
    linarith
  have f1 : ℓ-2*‖w‖≤tubeBallFunction x₀ R (x+w) := by
    have := tubeBallFunction_sub hR xB.le (w := w) (by linarith)
    linarith
  have i1 : 1-200*(‖w‖/ℓ)^4≤tubeInnerFactor Ω S ℓ (x+w) := by
    rw [tubeInnerFactor_of_mem mem]
    exact (tubeProfile_quartic hℓ (norm_nonneg w) (by linarith)).trans
      (tubeProfile_monotone hℓ d1)
  have j1 : 1-200*(2*‖w‖/ℓ)^4≤tubeProfile ℓ (tubeBallFunction x₀ R (x+w)) :=
    (tubeProfile_quartic hℓ (by positivity) (by linarith)).trans (tubeProfile_monotone hℓ f1)
  have u0 := tubeInnerFactor_nonneg Ω S ℓ (x+w)
  have u1 := tubeInnerFactor_le_one Ω S ℓ (x+w)
  have v0 := tubeProfile_nonneg ℓ (tubeBallFunction x₀ R (x+w))
  have v1 := tubeProfile_le_one ℓ (tubeBallFunction x₀ R (x+w))
  have key : 200*(‖w‖/ℓ)^4+200*(2*‖w‖/ℓ)^4=3400/ℓ^4*‖w‖^4 := by
    field_simp
    ring
  unfold tubeBarrier tubeBallFactor
  nlinarith [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 v1)]

/-- Collar and mean convexity of the barrier. -/
theorem tubeBarrier_meanConvex (hℓ : 0<ℓ) (hℓR : ℓ<R/2) (hΩ : IsOpen Ω)
    (apart : ∀ x∈Ω,infDist x S≤ℓ → 2*ℓ≤R-‖x-x₀‖)
    (regularNear : ∀ x∈Ω,0 < infDist x S → infDist x S<2*ℓ → TubeDistanceRegularAt S x) {x : 𝔼}
    (pos : 0<tubeBarrier Ω S x₀ R ℓ x) (lt : tubeBarrier Ω S x₀ R ℓ x<1) :
    fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x≠0 ∧ ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
      fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x w₁=0 → fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x w₂=0 →
        fderiv ℝ (fderiv ℝ (tubeBarrier Ω S x₀ R ℓ)) x w₁ w₁+
          fderiv ℝ (fderiv ℝ (tubeBarrier Ω S x₀ R ℓ)) x w₂ w₂≤0 := by
  have hR : 0<R := by linarith
  obtain ⟨xΩ,xB,dpos⟩ := tubeBarrier_pos hR hℓ pos
  have cd : Continuous (fun y => infDist y S) := continuous_infDist_pt S
  have cf : Continuous (tubeBallFunction x₀ R) := (tubeBallFunction_contDiff x₀ R).continuous
  by_cases small : infDist x S<ℓ
  · have far := apart x xΩ small.le
    have fgt := tubeBallFunction_gt hℓ hℓR far
    have eq : tubeBarrier Ω S x₀ R ℓ=ᶠ[𝓝 x] fun y => tubeProfile ℓ (infDist y S) := by
      filter_upwards [hΩ.mem_nhds xΩ,cf.continuousAt.eventually (lt_mem_nhds fgt)] with y hy hy'
      unfold tubeBarrier tubeBallFactor
      rw [tubeInnerFactor_of_mem hy,tubeProfile_of_ge hℓ hy'.le,mul_one]
    obtain ⟨sm,gr,_,tr⟩ := regularNear x xΩ dpos (by linarith)
    apply tube_barrier_transfer eq
    refine tube_comp_barrier (tubeProfile_contDiff ℓ) (sm.of_le (by simp)) ?_
      (tubeProfile_deriv_pos hℓ dpos small) tr
    intro h
    rw [h,norm_zero] at gr
    exact zero_ne_one gr
  · push Not at small
    have inner1 : tubeInnerFactor Ω S ℓ x=1 := by
      rw [tubeInnerFactor_of_mem xΩ,tubeProfile_of_ge hℓ small]
    have ballLt : tubeProfile ℓ (tubeBallFunction x₀ R x)<1 := by
      unfold tubeBarrier tubeBallFactor at lt
      rwa [inner1,one_mul] at lt
    have fsmall := tubeProfile_lt_one hℓ ballLt
    have fpos : 0<tubeBallFunction x₀ R x := (tubeBallFunction_pos_iff hR).2 xB
    have near : R-‖x-x₀‖<2*ℓ := by
      have := tubeBallFunction_ge_half hR xB.le
      linarith
    have dbig : ℓ< infDist x S := by
      by_contra h
      push Not at h
      have := apart x xΩ h
      linarith
    have eq : tubeBarrier Ω S x₀ R ℓ=ᶠ[𝓝 x] fun y => tubeProfile ℓ (tubeBallFunction x₀ R y) := by
      filter_upwards [hΩ.mem_nhds xΩ,cd.continuousAt.eventually (lt_mem_nhds dbig)] with y hy hy'
      unfold tubeBarrier tubeBallFactor
      rw [tubeInnerFactor_of_mem hy,tubeProfile_of_ge hℓ hy'.le,one_mul]
    have xne : x≠x₀ := by
      intro h
      rw [h,tubeBallFunction_self x₀ hR] at fsmall
      linarith
    apply tube_barrier_transfer eq
    refine tube_comp_barrier (tubeProfile_contDiff ℓ)
      ((tubeBallFunction_contDiff x₀ R).contDiffAt.of_le (by simp)) ?_
      (tubeProfile_deriv_pos hℓ fpos fsmall) ?_
    · intro h
      have hx : (fderiv ℝ (tubeBallFunction x₀ R) x) (x-x₀)=0 := by
        rw [h]
        rfl
      rw [show tubeBallFunction x₀ R=fun y => (R^2-‖y-x₀‖^2)/(2*R) from rfl,
        tube_ball_function_fderiv] at hx
      simp only [_root_.smul_apply,innerSL_apply_apply,smul_eq_mul,real_inner_self_eq_norm_sq] at hx
      have hn : 0<‖x-x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr xne)
      have hRi : 0<1/R := by positivity
      nlinarith [mul_pos hRi (pow_pos hn 2)]
    · intro w₁ w₂ _ _ _ _
      rw [show tubeBallFunction x₀ R=fun y => (R^2-‖y-x₀‖^2)/(2*R) from rfl,
        tube_ball_function_second,tube_ball_function_second]
      have hRi : 0<1/R := by positivity
      nlinarith [mul_nonneg hRi.le (sq_nonneg ‖w₁‖),mul_nonneg hRi.le (sq_nonneg ‖w₂‖)]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tubeBarrier_flat
#print axioms TwoAxisHelicoid.tubeBarrier_meanConvex
#print axioms TwoAxisHelicoid.tubeBarrier_compact
#print axioms TwoAxisHelicoid.tubeBarrier_core
