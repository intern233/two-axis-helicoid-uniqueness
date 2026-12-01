import TwoAxisHelicoid.TubeInteriorAvoidanceMaximum
import TwoAxisHelicoid.TubeHessianFrame
import TwoAxisHelicoid.TubeDistanceSigned
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
The strong maximum principle of a conformal harmonic disk against the
mean-convex parallel surfaces of a minimal surface (branch-point study §4.1,
steps 1–4).

Let `d = infDist · S` and let `X` be conformal and harmonic on the open unit
disk. Where `d` is `TubeDistanceRegularAt` (smooth, unit gradient, Hessian
killing the gradient, nonpositive Hessian trace on conformal pairs orthogonal
to the gradient — the mean convexity of the parallel surfaces, from
`tube_shape_trace_nonpos` through `tube_distance_regular_compact`):

* `tube_interior_avoid_composite_laplace_le`: `Δ(f∘X) ≤ M |∇(f∘X)|²` with `M`
  a bound for the Hessian (via `tube_hessian_frame`); this holds at branch
  points too;
* `tube_interior_avoid_exp_subharmonic`: hence `exp(-M f∘X)` is subharmonic;
* `tube_interior_avoid_contact`: if `d∘X ≥ c` near `z₁` and `d(X z₁) = c`,
  then `d∘X = c` near `z₁` (strong maximum principle
  `tube_interior_avoid_strong_max_eventually`);
* `tube_interior_avoid_dichotomy`: on the closed disk, if `d∘X ≥ c`
  everywhere and `d` is regular near every interior contact point, then either
  `d∘X > c` on the whole open disk, or `d∘X = c` on the whole closed disk.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Topology InnerProductSpace Function
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Laplacian of `f ∘ X` for a conformal harmonic map `X` and a function
whose Hessian kills its unit gradient `n` and has nonpositive trace on
conformal pairs orthogonal to `n`: `Δ(f∘X) ≤ M |∇(f∘X)|²`. -/
theorem tube_interior_avoid_composite_laplace_le {f : E → ℝ} {X : ℂ → E} {z : ℂ} {n : E}
    {M : ℝ} (smoothF : ContDiffAt ℝ 2 f (X z)) (smoothX : ContDiffAt ℝ 2 X z)
    (unit : ‖n‖=1) (gradient : ∀ v,fderiv ℝ f (X z) v=⟪n,v⟫)
    (kernel : ∀ v,fderiv ℝ (fderiv ℝ f) (X z) n v=0)
    (trace : ∀ w₁ w₂ : E,⟪n,w₁⟫=0 → ⟪n,w₂⟫=0 → ⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
      fderiv ℝ (fderiv ℝ f) (X z) w₁ w₁+fderiv ℝ (fderiv ℝ f) (X z) w₂ w₂≤0)
    (bound : ‖fderiv ℝ (fderiv ℝ f) (X z)‖≤ M)
    (conformal : ⟪fderiv ℝ X z 1,fderiv ℝ X z Complex.I⟫=0 ∧
      ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z Complex.I‖)
    (harmonic : planeSecondPartial X z 1+planeSecondPartial X z Complex.I=0) :
    planeSecondPartial (f ∘ X) z 1+planeSecondPartial (f ∘ X) z Complex.I≤
      M*((fderiv ℝ (f ∘ X) z 1)^2+(fderiv ℝ (f ∘ X) z Complex.I)^2) := by
  have symm : ∀ v w,fderiv ℝ (fderiv ℝ f) (X z) v w=fderiv ℝ (fderiv ℝ f) (X z) w v :=
    fun v w => (smoothF.isSymmSndFDerivAt (by norm_num)).eq v w
  have hb : ∀ u,⟪n,u⟫=0 → fderiv ℝ (fderiv ℝ f) (X z) u u≤ M*‖u‖^2 := by
    intro u _
    calc fderiv ℝ (fderiv ℝ f) (X z) u u≤|fderiv ℝ (fderiv ℝ f) (X z) u u| := le_abs_self _
      _ = ‖fderiv ℝ (fderiv ℝ f) (X z) u u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (X z)‖*‖u‖*‖u‖ := (fderiv ℝ (fderiv ℝ f) (X z)).le_opNorm₂ u u
      _ ≤ M*‖u‖*‖u‖ := by gcongr
      _ = M*‖u‖^2 := by ring
  have frame := tube_hessian_frame (fderiv ℝ (fderiv ℝ f) (X z)) symm unit kernel trace hb
    conformal.1 conformal.2
  have c1 := planeSecondPartial_comp smoothF smoothX 1
  have c2 := planeSecondPartial_comp smoothF smoothX Complex.I
  have chain (e : ℂ) : fderiv ℝ (f ∘ X) z e=⟪n,fderiv ℝ X z e⟫ := by
    rw [fderiv_comp z (smoothF.differentiableAt (by norm_num))
      (smoothX.differentiableAt (by norm_num))]
    exact gradient _
  rw [c1,c2,chain,chain]
  have lin : fderiv ℝ f (X z) (planeSecondPartial X z 1)+
      fderiv ℝ f (X z) (planeSecondPartial X z Complex.I)=0 := by
    rw [← map_add,harmonic,map_zero]
  linarith

end General

/-- A differential inequality `Δu ≤ M |∇u|²` with `M ≥ 0` makes `exp(-M u)`
subharmonic. -/
theorem tube_interior_avoid_exp_subharmonic {u : ℂ → ℝ} {z : ℂ} {M : ℝ} (hM : 0≤ M)
    (smooth : ContDiffAt ℝ 2 u z)
    (ineq : planeSecondPartial u z 1+planeSecondPartial u z Complex.I≤
      M*((fderiv ℝ u z 1)^2+(fderiv ℝ u z Complex.I)^2)) :
    0≤ planeSecondPartial (fun y => Real.exp (-M*u y)) z 1+
      planeSecondPartial (fun y => Real.exp (-M*u y)) z Complex.I := by
  rw [planeSecondPartial_exp_neg_mul smooth M 1,planeSecondPartial_exp_neg_mul smooth M Complex.I]
  have e := Real.exp_pos (-M*u z)
  have key : 0≤ M^2*((fderiv ℝ u z 1)^2+(fderiv ℝ u z Complex.I)^2)-
      M*(planeSecondPartial u z 1+planeSecondPartial u z Complex.I) := by
    have := mul_le_mul_of_nonneg_left ineq hM
    nlinarith
  nlinarith [mul_nonneg e.le key]

/-- **Contact principle.** A conformal harmonic map which stays on the far
side `{d ≥ c}` of a parallel surface of `S` near a parameter point and touches
`{d = c}` there, where `d` is regular, lies in `{d = c}` near that point. -/
theorem tube_interior_avoid_contact {S : Set 𝔼} {X : ℂ → 𝔼} {z₁ : ℂ} {c : ℝ}
    (regular : ∀ᶠ y in 𝓝 (X z₁),TubeDistanceRegularAt S y)
    (smoothX : ∀ᶠ z in 𝓝 z₁,ContDiffAt ℝ 2 X z)
    (conformal : ∀ᶠ z in 𝓝 z₁,⟪fderiv ℝ X z 1,fderiv ℝ X z Complex.I⟫=0 ∧
      ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z Complex.I‖)
    (harmonic : ∀ᶠ z in 𝓝 z₁,planeSecondPartial X z 1+planeSecondPartial X z Complex.I=0)
    (lower : ∀ᶠ z in 𝓝 z₁,c≤ infDist (X z) S) (touch : infDist (X z₁) S=c) :
    ∀ᶠ z in 𝓝 z₁,infDist (X z) S=c := by
  -- a Hessian bound near the contact point
  have reg₁ := regular.self_of_nhds
  have smooth₁ : ContDiffAt ℝ 2 (fun y => infDist y S) (X z₁) := reg₁.1.of_le (by simp)
  have hessCont := ((smooth₁.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  obtain ⟨M,hM⟩ : ∃ M : ℝ,M=‖fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z₁)‖+1 :=
    ⟨_,rfl⟩
  have Mpos : 0< M := by rw [hM]; positivity
  have nearBound : ∀ᶠ y in 𝓝 (X z₁),‖fderiv ℝ (fderiv ℝ (fun y => infDist y S)) y‖< M := by
    rw [hM]
    exact hessCont.norm.eventually (gt_mem_nhds (lt_add_one _))
  have Xcont : ContinuousAt X z₁ := smoothX.self_of_nhds.continuousAt
  have pulled : ∀ᶠ z in 𝓝 z₁,TubeDistanceRegularAt S (X z) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z)‖< M :=
    Xcont.eventually (regular.and nearBound)
  -- `exp(-M d∘X)` is subharmonic near the contact point
  have sub : ∀ᶠ z in 𝓝 z₁,ContDiffAt ℝ 2 (fun y => Real.exp (-M*infDist (X y) S)) z ∧
      0≤ planeSecondPartial (fun y => Real.exp (-M*infDist (X y) S)) z 1+
        planeSecondPartial (fun y => Real.exp (-M*infDist (X y) S)) z Complex.I := by
    filter_upwards [pulled,smoothX,conformal,harmonic] with z hreg hX hconf hharm
    obtain ⟨⟨sm,unitG,kern,conv⟩,hb⟩ := hreg
    have smF : ContDiffAt ℝ 2 (fun y => infDist y S) (X z) := sm.of_le (by simp)
    have comp : ContDiffAt ℝ 2 ((fun y => infDist y S) ∘ X) z := smF.comp z hX
    have grad (v : 𝔼) : fderiv ℝ (fun y => infDist y S) (X z) v=
        ⟪(toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) (X z)),v⟫ :=
      toDual_symm_apply.symm
    have unitN : ‖(toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) (X z))‖=1 := by
      rw [LinearIsometryEquiv.norm_map,unitG]
    have kernN (v : 𝔼) : fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z)
        ((toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) (X z))) v=0 := by
      rw [kern]
      rfl
    have ineq := tube_interior_avoid_composite_laplace_le smF hX unitN grad kernN
      (fun w₁ w₂ h₁ h₂ o e => conv w₁ w₂ o e (by rw [grad]; exact h₁) (by rw [grad]; exact h₂))
      hb.le hconf hharm
    exact ⟨Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul comp),
      tube_interior_avoid_exp_subharmonic Mpos.le comp ineq⟩
  have maximum : IsLocalMax (fun y => Real.exp (-M*infDist (X y) S)) z₁ := by
    filter_upwards [lower] with z hz
    apply Real.exp_le_exp.mpr
    rw [touch]
    nlinarith [mul_le_mul_of_nonneg_left hz Mpos.le]
  have plateau := tube_interior_avoid_strong_max_eventually (sub.mono fun _ h => h.1)
    (sub.mono fun _ h => h.2) maximum
  filter_upwards [plateau] with z hz
  have e := Real.exp_injective hz
  rw [touch] at e
  exact mul_left_cancel₀ (neg_ne_zero.mpr Mpos.ne') e

/-- **Dichotomy on the disk.** A conformal harmonic disk in `{d ≥ c}`, with `d`
regular near every interior contact point, either lies in `{d > c}` on the
open disk or in `{d = c}` on the closed disk. -/
theorem tube_interior_avoid_dichotomy {S : Set 𝔼} {X : ℂ → 𝔼} {c : ℝ}
    (continuousX : ContinuousOn X (closedBall (0:ℂ) 1))
    (smoothX : ∀ z∈ball (0:ℂ) 1,ContDiffAt ℝ 2 X z)
    (conformal : ∀ z∈ball (0:ℂ) 1,⟪fderiv ℝ X z 1,fderiv ℝ X z Complex.I⟫=0 ∧
      ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z Complex.I‖)
    (harmonic : ∀ z∈ball (0:ℂ) 1,planeSecondPartial X z 1+planeSecondPartial X z Complex.I=0)
    (lower : ∀ z∈closedBall (0:ℂ) 1,c≤ infDist (X z) S)
    (regular : ∀ z∈ball (0:ℂ) 1,infDist (X z) S=c → ∀ᶠ y in 𝓝 (X z),TubeDistanceRegularAt S y) :
    (∀ z∈ball (0:ℂ) 1,c< infDist (X z) S) ∨ (∀ z∈closedBall (0:ℂ) 1,infDist (X z) S=c) := by
  by_cases noContact : ∀ z∈ball (0:ℂ) 1,infDist (X z) S≠c
  · left
    intro z hz
    exact lt_of_le_of_ne (lower z (ball_subset_closedBall hz)) (noContact z hz).symm
  right
  push Not at noContact
  obtain ⟨z₀,hz₀,touch₀⟩ := noContact
  have nearBall (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ∀ᶠ y in 𝓝 z,y∈ball (0:ℂ) 1 :=
    isOpen_ball.mem_nhds hz
  have openA : IsOpen {z | z∈ball (0:ℂ) 1 ∧ infDist (X z) S=c} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz,hc⟩
    have contact := tube_interior_avoid_contact (regular z hz hc)
      ((nearBall z hz).mono fun y hy => smoothX y hy)
      ((nearBall z hz).mono fun y hy => conformal y hy)
      ((nearBall z hz).mono fun y hy => harmonic y hy)
      ((nearBall z hz).mono fun y hy => lower y (ball_subset_closedBall hy)) hc
    filter_upwards [nearBall z hz,contact] with y hy hc' using ⟨hy,hc'⟩
  have contClosed : ContinuousOn (fun z => infDist (X z) S) (closedBall (0:ℂ) 1) :=
    (continuous_infDist_pt S).comp_continuousOn continuousX
  have openB : IsOpen (ball (0:ℂ) 1∩(fun z => infDist (X z) S)⁻¹' {c}ᶜ) :=
    (contClosed.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      isClosed_singleton.isOpen_compl
  have cover : ball (0:ℂ) 1⊆{z | z∈ball (0:ℂ) 1 ∧ infDist (X z) S=c}∪
      (ball (0:ℂ) 1∩(fun z => infDist (X z) S)⁻¹' {c}ᶜ) := by
    intro z hz
    by_cases h : infDist (X z) S=c
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,h⟩
  have disjoint : Disjoint {z | z∈ball (0:ℂ) 1 ∧ infDist (X z) S=c}
      (ball (0:ℂ) 1∩(fun z => infDist (X z) S)⁻¹' {c}ᶜ) := by
    rw [Set.disjoint_left]
    rintro z ⟨_,h⟩ ⟨_,h'⟩
    exact h' h
  have all := (convex_ball (0:ℂ) 1).isPreconnected.subset_left_of_subset_union openA openB
    disjoint cover ⟨z₀,hz₀,hz₀,touch₀⟩
  have eqBall : EqOn (fun z => infDist (X z) S) (fun _ => c) (ball (0:ℂ) 1) :=
    fun z hz => (all hz).2
  have eqClosed := eqBall.of_subset_closure contClosed continuousOn_const ball_subset_closedBall
    (closure_ball (0:ℂ) one_ne_zero).symm.subset
  exact fun z hz => eqClosed hz

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_interior_avoid_composite_laplace_le
#print axioms TwoAxisHelicoid.tube_interior_avoid_exp_subharmonic
#print axioms TwoAxisHelicoid.tube_interior_avoid_contact
#print axioms TwoAxisHelicoid.tube_interior_avoid_dichotomy
