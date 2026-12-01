import TwoAxisHelicoid.TubeRegionBarrier
import TwoAxisHelicoid.TubeFlatIndicator
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Cutoff.Basic

/-!
Smoothness of the product barrier with corners.

At a point of `S` adjacent to `Ω` (inside the ball or on the sphere) the
barrier equals `Ω.indicator F` near the point, where
`F = (ψ(τc/ℓ) + ψ(-τc/ℓ))·ψ(f/ℓ)`, `τc` is a signed coordinate with
`|τ| = d` cut off by a bump (`DifferentialGeometry.Analysis.exists_bump_one_on`,
`contDiff_cutoff_smul` from `Vendor/Plateau/Analysis/Calculus/Cutoff/Basic`),
and `f` is the ball function. `F` is flat on its zero set, and `Ω` is
relatively clopen in `{F ≠ 0} ⊆ B \ S`, so the flat-indicator lemma applies.
At a sphere point adjacent to `Ω` but off `S` the barrier is
`ψ(d/ℓ)·ψ(f/ℓ)` near the point.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem tubeProfile_abs {ℓ : ℝ} (hℓ : 0<ℓ) (t : ℝ) :
    tubeProfile ℓ |t|=tubeProfile ℓ t+tubeProfile ℓ (-t) := by
  rcases le_or_gt 0 t with h|h
  · rw [abs_of_nonneg h,tubeProfile_of_nonpos hℓ (by linarith : -t≤0),add_zero]
  · rw [abs_of_neg h,tubeProfile_of_nonpos hℓ h.le,zero_add]

theorem tubeProfile_flat {ℓ : ℝ} (hℓ : 0<ℓ) {s : ℝ} (hs : s≤0) : TubeFlatAt (tubeProfile ℓ) s :=
  tubeFlatAt_of_nonpos (tubeProfile_contDiff ℓ) (fun _ h => tubeProfile_of_nonpos hℓ h) hs

variable {S Ω : Set 𝔼} {x₀ : 𝔼} {R ℓ : ℝ}

set_option maxHeartbeats 8000000 in
/-- Smoothness of the product barrier, corners included. -/
theorem tubeBarrier_contDiff_corner (hℓ : 0<ℓ) (hℓR : ℓ<R/2) (closed : IsClosed S)
    (hΩ : IsOpen Ω) (hsub : Ω⊆ball x₀ R \ S) (clopen : IsOpen ((ball x₀ R \ S) \ Ω))
    (smoothNear : ∀ x∈closedBall x₀ R,0 < infDist x S → infDist x S<2*ℓ →
      ContDiffAt ℝ ∞ (fun y => infDist y S) x)
    (signed : ∀ p∈S,∃ τ : 𝔼 → ℝ,∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ τ y ∧ infDist y S=|τ y|) :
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
  have outside : ∀ y,R≤‖y-x₀‖ → tubeBallFactor x₀ R ℓ y=0 := fun y hy => by
    unfold tubeBallFactor
    apply tubeProfile_of_nonpos hℓ
    unfold tubeBallFunction
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith [norm_nonneg (y-x₀)]
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  show ContDiffAt ℝ ∞ (fun y => tubeInnerFactor Ω S ℓ y*tubeBallFactor x₀ R ℓ y) x
  by_cases hA : R<‖x-x₀‖
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [cn.continuousAt.eventually (lt_mem_nhds hA)] with y hy
    rw [outside y hy.le,mul_zero]
  push Not at hA
  by_cases hB : x∈closure Ω
  swap
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hB] with y hy
    have hyΩ : y∉Ω := fun h => hy (subset_closure h)
    rw [tubeInnerFactor_of_not_mem hyΩ,zero_mul]
  by_cases hC : x∈Ω
  · have dpos : 0 < infDist x S := (closed.notMem_iff_infDist_pos hS).1 (hsub hC).2
    refine ContDiffAt.mul ?_ ballSmooth.contDiffAt
    by_cases hd : infDist x S<2*ℓ
    · have xb : x∈closedBall x₀ R := ball_subset_closedBall (hsub hC).1
      apply ((tubeProfile_contDiff ℓ).contDiffAt.comp x
        (smoothNear x xb dpos hd)).congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hC] with y hy
      exact tubeInnerFactor_of_mem hy
    · push Not at hd
      apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hC,
        cd.continuousAt.eventually (lt_mem_nhds (by linarith : ℓ < infDist x S))] with y hy hy'
      rw [tubeInnerFactor_of_mem hy,tubeProfile_of_ge hℓ hy'.le]
  by_cases hxS : x∈S
  · -- a point of `S` adjacent to `Ω`: the flat-indicator description
    obtain ⟨τ,hτ⟩ := signed x hxS
    obtain ⟨ρ₀,ρ₀pos,hρ₀⟩ := Metric.mem_nhds_iff.mp hτ
    have τon : ContDiffOn ℝ ∞ τ (ball x ρ₀) := fun y hy => (hρ₀ hy).1.contDiffWithinAt
    obtain ⟨χ,χs,χone,χsupp,χrange⟩ := DifferentialGeometry.Analysis.exists_bump_one_on
      (isCompact_closedBall x (ρ₀/2)) isOpen_ball (closedBall_subset_ball (half_lt_self ρ₀pos))
    have τcs : ContDiff ℝ ∞ (fun y => χ y•τ y) :=
      DifferentialGeometry.Analysis.contDiff_cutoff_smul isOpen_ball χs χsupp τon
    set τc := fun y => χ y•τ y with hτc
    have offτc : ∀ y,τc y≠0 → y∈ball x ρ₀ ∧ τ y≠0 := fun y hy => by
      have hχ : χ y≠0 := fun h => hy (by rw [hτc]; simp [h])
      refine ⟨χsupp (subset_tsupport _ hχ),fun h => hy (by rw [hτc]; simp [h])⟩
    let E := fun y => tubeProfile ℓ (τc y)+tubeProfile ℓ (-τc y)
    have Es : ContDiff ℝ ∞ E :=
      ((tubeProfile_contDiff ℓ).comp τcs).add ((tubeProfile_contDiff ℓ).comp τcs.neg)
    let F := fun y => E y*tubeBallFactor x₀ R ℓ y
    have Fs : ContDiff ℝ ∞ F := Es.mul ballSmooth
    let Z := {y | F y=0}
    have E0 : ∀ y,E y=0 → τc y=0 := fun y hy => by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · have : 0<tubeProfile ℓ (-τc y) := (tubeProfile_pos_iff hℓ).2 (by linarith)
        have := tubeProfile_nonneg ℓ (τc y)
        change tubeProfile ℓ (τc y)+tubeProfile ℓ (-τc y)=0 at hy
        linarith
      · have : 0<tubeProfile ℓ (τc y) := (tubeProfile_pos_iff hℓ).2 h
        have := tubeProfile_nonneg ℓ (-τc y)
        change tubeProfile ℓ (τc y)+tubeProfile ℓ (-τc y)=0 at hy
        linarith
    have Fcompl : Zᶜ⊆ball x₀ R \ S := by
      intro y hy
      have hy' : F y≠0 := hy
      have hE : E y≠0 := fun h => hy' (by change E y*_=0; rw [h,zero_mul])
      have hb : tubeBallFactor x₀ R ℓ y≠0 := fun h => hy' (by change _*tubeBallFactor x₀ R ℓ y=0; rw [h,mul_zero])
      have yB : y∈ball x₀ R := by
        by_contra h
        rw [mem_ball,dist_eq_norm,not_lt] at h
        exact hb (outside y h)
      obtain ⟨yb,τne⟩ := offτc y (fun h => hE (by change tubeProfile ℓ _+tubeProfile ℓ _=0; rw [h,neg_zero,tubeProfile_of_nonpos hℓ le_rfl,add_zero]))
      refine ⟨yB,fun yS => τne ?_⟩
      have := (hρ₀ yb).2
      rw [infDist_zero_of_mem yS] at this
      exact abs_eq_zero.mp this.symm
    have flat : ∀ z∈Z,TubeFlatAt F z := by
      intro z hz
      have hz' : E z*tubeBallFactor x₀ R ℓ z=0 := hz
      rcases mul_eq_zero.mp hz' with h|h
      · have t0 := E0 z h
        have fl : TubeFlatAt E z := tubeFlatAt_add ((tubeProfile_contDiff ℓ).comp τcs)
          ((tubeProfile_contDiff ℓ).comp τcs.neg)
          (tubeFlatAt_comp (tubeProfile_contDiff ℓ) τcs (tubeProfile_flat hℓ (le_of_eq t0)))
          (tubeFlatAt_comp (tubeProfile_contDiff ℓ) τcs.neg
            (tubeProfile_flat hℓ (by rw [t0,neg_zero])))
        exact tubeFlatAt_mul_left Es ballSmooth fl
      · have fz : tubeBallFunction x₀ R z≤0 := by
          by_contra hpos
          push Not at hpos
          have : 0<tubeBallFactor x₀ R ℓ z := (tubeProfile_pos_iff hℓ).2 hpos
          linarith
        have fl : TubeFlatAt (tubeBallFactor x₀ R ℓ) z :=
          tubeFlatAt_comp (tubeProfile_contDiff ℓ) (tubeBallFunction_contDiff x₀ R)
            (tubeProfile_flat hℓ fz)
        exact tubeFlatAt_mul_right Es ballSmooth fl
    have Zopen : IsOpen Zᶜ := (isClosed_eq Fs.continuous continuous_const).isOpen_compl
    have Aopen : IsOpen (Ω∩Zᶜ) := hΩ.inter Zopen
    have A'open : IsOpen (Zᶜ \ (Ω∩Zᶜ)) := by
      have : Zᶜ \ (Ω∩Zᶜ)=Zᶜ∩((ball x₀ R \ S) \ Ω) := by
        ext y
        constructor
        · rintro ⟨h1,h2⟩
          exact ⟨h1,Fcompl h1,fun h => h2 ⟨h,h1⟩⟩
        · rintro ⟨h1,_,h3⟩
          exact ⟨h1,fun h => h3 h.1⟩
      rw [this]
      exact Zopen.inter clopen
    have disj : Disjoint (Ω∩Zᶜ) Z := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2
    have ind := tube_contDiff_indicator disj Aopen A'open Fs flat
    apply ind.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos ρ₀pos))] with y hy
    have yb : y∈ball x ρ₀ := ball_subset_ball (half_le_self ρ₀pos.le) hy
    have χ1 : χ y=1 := χone (ball_subset_closedBall hy)
    have τy : τc y=τ y := by rw [hτc]; simp [χ1]
    by_cases hyΩ : y∈Ω
    · rw [tubeInnerFactor_of_mem hyΩ,(hρ₀ yb).2,tubeProfile_abs hℓ]
      by_cases hz : F y=0
      · have : y∉Ω∩Zᶜ := fun h => h.2 hz
        rw [indicator_of_notMem this]
        change (tubeProfile ℓ (τ y)+tubeProfile ℓ (-τ y))*tubeBallFactor x₀ R ℓ y=0
        rw [← τy]
        exact hz
      · have mem : y∈Ω∩Zᶜ := ⟨hyΩ,hz⟩
        rw [indicator_of_mem mem]
        change _=(tubeProfile ℓ (τc y)+tubeProfile ℓ (-τc y))*tubeBallFactor x₀ R ℓ y
        rw [τy]
    · have : y∉Ω∩Zᶜ := fun h => hyΩ h.1
      rw [indicator_of_notMem this,tubeInnerFactor_of_not_mem hyΩ,zero_mul]
  · -- a sphere point adjacent to `Ω`, off `S`
    have hsph : ‖x-x₀‖=R := by
      rcases hA.lt_or_eq with hlt|heq
      · exfalso
        have hx : x∈(ball x₀ R \ S) \ Ω := ⟨⟨by rw [mem_ball,dist_eq_norm]; exact hlt,hxS⟩,hC⟩
        obtain ⟨y,hy1,hy2⟩ := mem_closure_iff.mp hB _ clopen hx
        exact hy1.2 hy2
      · exact heq
    obtain ⟨ρ₀,ρ₀pos,hρ₀⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x hxS
    have inA : ball x ρ₀∩ball x₀ R⊆ball x₀ R \ S := fun y hy => ⟨hy.2,hρ₀ hy.1⟩
    have meets : (ball x ρ₀∩ball x₀ R∩Ω).Nonempty := by
      obtain ⟨z,hz1,hz2⟩ := mem_closure_iff.mp hB _ isOpen_ball (mem_ball_self ρ₀pos)
      exact ⟨z,⟨hz1,(hsub hz2).1⟩,hz2⟩
    have inΩ : ball x ρ₀∩ball x₀ R⊆Ω := by
      rcases tube_region_trichotomy hΩ clopen
        (((convex_ball x _).inter (convex_ball x₀ R)).isPreconnected) inA with h|h
      · exact h
      · obtain ⟨z,hz⟩ := meets
        rw [h] at hz
        exact hz.elim
    have dpos : 0 < infDist x S := (closed.notMem_iff_infDist_pos hS).1 hxS
    have loc : ContDiffAt ℝ ∞ (fun y => tubeProfile ℓ (infDist y S)) x := by
      by_cases hd : infDist x S<2*ℓ
      · exact (tubeProfile_contDiff ℓ).contDiffAt.comp x
          (smoothNear x (by rw [mem_closedBall,dist_eq_norm,hsph]) dpos hd)
      · push Not at hd
        apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
        filter_upwards [cd.continuousAt.eventually (lt_mem_nhds (by linarith : ℓ < infDist x S))]
          with y hy
        exact tubeProfile_of_ge hℓ hy.le
    apply (loc.mul ballSmooth.contDiffAt).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ρ₀pos)] with y hy
    by_cases hyB : y∈ball x₀ R
    · rw [tubeInnerFactor_of_mem (inΩ ⟨hy,hyB⟩)]
    · rw [mem_ball,dist_eq_norm,not_lt] at hyB
      rw [outside y hyB,mul_zero,mul_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tubeBarrier_contDiff_corner
