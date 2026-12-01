import TwoAxisHelicoid.TubeRegionBarrier

/-!
Smoothness of the product barrier.

At points of `Ω` the distance is smooth in the collar and the inner factor
is `1` beyond it; off the closure of `Ω` or outside the ball the barrier
vanishes; at a point of `S` inside the ball the two local sides of `S` are
each contained in `Ω` or disjoint from it, so the inner factor is a sum of
profiles of the signed coordinate; at a point of the sphere adjacent to `Ω`
(which is away from `S` by the separation hypothesis) the barrier is the
ball factor.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The local-sides property of a closed set; `tube_local_sides` provides it
for closed embedded regular surfaces. -/
def TubeLocalSidesProperty (S : Set 𝔼) : Prop :=
  ∀ p∈S,∀ ρ>0,∃ (τ : 𝔼 → ℝ) (Spos Sneg : Set 𝔼),IsPreconnected Spos ∧ IsPreconnected Sneg ∧
    Spos⊆ball p ρ ∧ Sneg⊆ball p ρ ∧ (∀ y∈Spos,y∉S) ∧ (∀ y∈Sneg,y∉S) ∧
    ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ τ y ∧ infDist y S=|τ y| ∧ (0 < τ y → y∈Spos) ∧ (τ y<0 → y∈Sneg)

variable {S Ω : Set 𝔼} {x₀ : 𝔼} {R ℓ : ℝ}

set_option maxHeartbeats 4000000 in
theorem tubeBarrier_contDiff (hℓ : 0<ℓ) (hℓR : ℓ<R/2) (closed : IsClosed S) (hΩ : IsOpen Ω)
    (hsub : Ω⊆ball x₀ R \ S) (clopen : IsOpen ((ball x₀ R \ S) \ Ω))
    (apart : ∀ x∈Ω,infDist x S≤ℓ → 2*ℓ≤R-‖x-x₀‖)
    (smoothNear : ∀ x∈Ω,0 < infDist x S → infDist x S<2*ℓ →
      ContDiffAt ℝ ∞ (fun y => infDist y S) x)
    (sides : TubeLocalSidesProperty S) :
    ContDiff ℝ ∞ (tubeBarrier Ω S x₀ R ℓ) := by
  have hR : 0<R := by linarith
  rcases S.eq_empty_or_nonempty with hS|hS
  · have zero : tubeBarrier Ω S x₀ R ℓ=fun _ => 0 := by
      funext y
      unfold tubeBarrier
      by_cases hy : y∈Ω
      · rw [tubeInnerFactor_of_mem hy,hS,infDist_empty,tubeProfile_of_nonpos hℓ le_rfl,zero_mul]
      · rw [tubeInnerFactor_of_not_mem hy,zero_mul]
    rw [zero]
    exact contDiff_const
  have ballSmooth := tubeBallFactor_contDiff x₀ R ℓ
  have cn : Continuous (fun y : 𝔼 => ‖y-x₀‖) := continuous_norm.comp (continuous_id.sub continuous_const)
  have cd : Continuous (fun y => infDist y S) := continuous_infDist_pt S
  have dpos : ∀ y∈Ω,0 < infDist y S := fun y hy =>
    (closed.notMem_iff_infDist_pos hS).1 (hsub hy).2
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  show ContDiffAt ℝ ∞ (fun y => tubeInnerFactor Ω S ℓ y*tubeBallFactor x₀ R ℓ y) x
  by_cases hA : R<‖x-x₀‖
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [cn.continuousAt.eventually (lt_mem_nhds hA)] with y hy
    have : tubeBallFunction x₀ R y≤0 := by
      unfold tubeBallFunction
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith
    show tubeInnerFactor Ω S ℓ y*tubeProfile ℓ (tubeBallFunction x₀ R y)=0
    rw [tubeProfile_of_nonpos hℓ this,mul_zero]
  push Not at hA
  by_cases hB : x∈closure Ω
  swap
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hB] with y hy
    have hyΩ : y∉Ω := fun h => hy (subset_closure h)
    show tubeInnerFactor Ω S ℓ y*tubeBallFactor x₀ R ℓ y=0
    rw [tubeInnerFactor_of_not_mem hyΩ,zero_mul]
  by_cases hC : x∈Ω
  · refine ContDiffAt.mul ?_ ballSmooth.contDiffAt
    by_cases hd : infDist x S<2*ℓ
    · apply ((tubeProfile_contDiff ℓ).contDiffAt.comp x
        (smoothNear x hC (dpos x hC) hd)).congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hC] with y hy
      show tubeInnerFactor Ω S ℓ y=tubeProfile ℓ (infDist y S)
      exact tubeInnerFactor_of_mem hy
    · push Not at hd
      apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hC,
        cd.continuousAt.eventually (lt_mem_nhds (by linarith : ℓ < infDist x S))] with y hy hy'
      show tubeInnerFactor Ω S ℓ y=1
      rw [tubeInnerFactor_of_mem hy,tubeProfile_of_ge hℓ hy'.le]
  rcases hA.lt_or_eq with hlt|heq
  · -- a point of `S` inside the ball
    have hxS : x∈S := by
      by_contra hxS
      have hx : x∈(ball x₀ R \ S) \ Ω := ⟨⟨by rw [mem_ball,dist_eq_norm]; exact hlt,hxS⟩,hC⟩
      obtain ⟨y,hy1,hy2⟩ := mem_closure_iff.mp hB _ clopen hx
      exact hy1.2 hy2
    obtain ⟨τ,Spos,Sneg,cpos,cneg,bpos,bneg,offpos,offneg,near⟩ :=
      sides x hxS (R-‖x-x₀‖) (by linarith)
    have inA : ∀ T : Set 𝔼,T⊆ball x (R-‖x-x₀‖) → (∀ y∈T,y∉S) → T⊆ball x₀ R \ S := by
      intro T hT hoff y hy
      refine ⟨?_,hoff y hy⟩
      have h1 := hT hy
      rw [mem_ball,dist_eq_norm] at h1 ⊢
      have : ‖y-x₀‖≤‖y-x‖+‖x-x₀‖ := by
        have e : y-x₀=(y-x)+(x-x₀) := by abel
        rw [e]
        exact norm_add_le _ _
      linarith
    have side : ∀ T : Set 𝔼,IsPreconnected T → T⊆ball x (R-‖x-x₀‖) → (∀ y∈T,y∉S) →
        ∃ a : ℝ,∀ y∈T,tubeInnerFactor Ω S ℓ y=a*tubeProfile ℓ (infDist y S) := by
      intro T hT hTb hoff
      rcases tube_region_trichotomy hΩ clopen hT (inA T hTb hoff) with h|h
      · exact ⟨1,fun y hy => by rw [tubeInnerFactor_of_mem (h hy),one_mul]⟩
      · refine ⟨0,fun y hy => ?_⟩
        have : y∉Ω := fun hyΩ => (Set.eq_empty_iff_forall_notMem.mp h) y ⟨hy,hyΩ⟩
        rw [tubeInnerFactor_of_not_mem this,zero_mul]
    obtain ⟨a,ha⟩ := side Spos cpos bpos offpos
    obtain ⟨b,hb⟩ := side Sneg cneg bneg offneg
    have τsmooth : ContDiffAt ℝ ∞ τ x := near.self_of_nhds.1
    refine ContDiffAt.mul ?_ ballSmooth.contDiffAt
    have loc : ContDiffAt ℝ ∞ (fun y => a*tubeProfile ℓ (τ y)+b*tubeProfile ℓ (-τ y)) x :=
      (contDiffAt_const.mul ((tubeProfile_contDiff ℓ).contDiffAt.comp x τsmooth)).add
        (contDiffAt_const.mul ((tubeProfile_contDiff ℓ).contDiffAt.comp x τsmooth.neg))
    apply loc.congr_of_eventuallyEq
    filter_upwards [near] with y hy
    obtain ⟨_,hd,hpos,hneg⟩ := hy
    show tubeInnerFactor Ω S ℓ y=a*tubeProfile ℓ (τ y)+b*tubeProfile ℓ (-τ y)
    rcases lt_trichotomy (τ y) 0 with h|h|h
    · rw [hb y (hneg h),hd,abs_of_neg h,tubeProfile_of_nonpos hℓ h.le,mul_zero,zero_add]
    · have yS : y∈S := (closed.mem_iff_infDist_zero hS).2 (by rw [hd,h,abs_zero])
      have : y∉Ω := fun hy => (hsub hy).2 yS
      rw [tubeInnerFactor_of_not_mem this,h,neg_zero,tubeProfile_of_nonpos hℓ le_rfl,mul_zero,
        mul_zero,add_zero]
    · rw [ha y (hpos h),hd,abs_of_pos h,tubeProfile_of_nonpos hℓ (by linarith : -τ y≤0),mul_zero,
        add_zero]
  · -- a point of the sphere adjacent to `Ω`
    have hxS : x∉S := by
      intro hxS
      obtain ⟨y,hyΩ,hy⟩ := Metric.mem_closure_iff.mp hB (ℓ/2) (by linarith)
      have hd : infDist y S≤ℓ := by
        have := infDist_le_dist_of_mem (x := y) hxS
        rw [dist_comm] at this
        linarith
      have far := apart y hyΩ hd
      have : ‖x-x₀‖≤‖x-y‖+‖y-x₀‖ := by
        have e : x-x₀=(x-y)+(y-x₀) := by abel
        rw [e]
        exact norm_add_le _ _
      rw [dist_eq_norm] at hy
      linarith
    obtain ⟨ρ₀,ρ₀pos,hρ₀⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x hxS
    have ρpos : 0<min ρ₀ ℓ := lt_min ρ₀pos hℓ
    have inA : ball x (min ρ₀ ℓ)∩ball x₀ R⊆ball x₀ R \ S := fun y hy =>
      ⟨hy.2,hρ₀ (ball_subset_ball (min_le_left _ _) hy.1)⟩
    have meets : (ball x (min ρ₀ ℓ)∩ball x₀ R∩Ω).Nonempty := by
      obtain ⟨z,hz1,hz2⟩ := mem_closure_iff.mp hB _ isOpen_ball (mem_ball_self ρpos)
      exact ⟨z,⟨hz1,(hsub hz2).1⟩,hz2⟩
    have inΩ : ball x (min ρ₀ ℓ)∩ball x₀ R⊆Ω := by
      rcases tube_region_trichotomy hΩ clopen
        (((convex_ball x _).inter (convex_ball x₀ R)).isPreconnected) inA with h|h
      · exact h
      · obtain ⟨z,hz⟩ := meets
        rw [h] at hz
        exact hz.elim
    apply ballSmooth.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ρpos)] with y hy
    show tubeInnerFactor Ω S ℓ y*tubeBallFactor x₀ R ℓ y=tubeBallFactor x₀ R ℓ y
    by_cases hyB : y∈ball x₀ R
    · have yΩ := inΩ ⟨hy,hyB⟩
      have dbig : ℓ < infDist y S := by
        by_contra h
        push Not at h
        have far := apart y yΩ h
        have : ‖x-x₀‖≤‖x-y‖+‖y-x₀‖ := by
          have e : x-x₀=(x-y)+(y-x₀) := by abel
          rw [e]
          exact norm_add_le _ _
        rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
        have := min_le_right ρ₀ ℓ
        linarith
      rw [tubeInnerFactor_of_mem yΩ,tubeProfile_of_ge hℓ dbig.le,one_mul]
    · have : tubeBallFunction x₀ R y≤0 := by
        rw [mem_ball,dist_eq_norm,not_lt] at hyB
        unfold tubeBallFunction
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        nlinarith [norm_nonneg (y-x₀)]
      unfold tubeBallFactor
      rw [tubeProfile_of_nonpos hℓ this,mul_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tubeBarrier_contDiff
