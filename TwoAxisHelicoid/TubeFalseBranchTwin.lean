import TwoAxisHelicoid.TubeFalseBranchTwinJump
import TwoAxisHelicoid.TubeFalseBranchTwinGlobal
import TwoAxisHelicoid.TubeBranchArcGeneral
import TwoAxisHelicoid.SmoothImmersionLeftInverse

/-!
# False branch points: the twin-degree contradiction

branch-point-study §4, assembled. Let `X : D̄ → ℝ³` be continuous, harmonic and weakly conformal
on the open disk `D`, with boundary trace `X ∘ e^{iθ} = γ ∘ σ`, where `γ` is an embedded `C¹`
loop with nonvanishing derivative and `σ` has degree `±1`. Assume **interior avoidance (IA)**:
`X(D) ∩ γ = ∅`. IA is an explicit hypothesis here; it is proved elsewhere for the core-boundary
variant of the F6 disks.

* `tube_twin_trivial` (**N₊ = 1**): conformal twins are trivial. If the common class size `N₊`
  (constant on `W` by `tube_twin_card_const`) were at least `2`, take the projection `Π` and the
  ball of winding-one points of `tube_twin_space_projection` (corrected direction choice), a
  value `w` there that is regular for `Π ∘ X` and off the countable set `Π(X(B))`
  (`tube_twin_generic_value`), and its finite fibre `Z ⊆ W`. Then
  `∑_{z ∈ Z} sgn det D(Π∘X)(z) = deg σ · 1 = ±1` (`tube_twin_signed_count`,
  `tube_twin_trace_degree`). `Z` is a union of twin classes, each of size `N₊` and of constant
  sign (`tube_twin_sign_eq`), so `N₊ ∣ ±1`: a contradiction.
* `tube_twin_rotation_map`: a symmetry `X ∘ ψ ∘ (c ·) = X ∘ ψ` of an inverse root chart `ψ`
  (`‖c‖ = 1`, `ψ` within `1/2` of the identity in derivative) gives twin maps `ψ l ↦ ψ (c l)`.
* `tube_twin_not_fully_false` (**no fully false branch points**): at a branch point of order
  `m ≥ 1`, with the inverse root coordinate `ψ` of `branch_root_inverse_data`, the difference
  `D₁(l) = h(ψ l) - h(ψ(ω l))`, `ω = e^{2πi/(m+1)}`, does not vanish on a punctured
  neighbourhood of `0`. Otherwise `ψ l₀ ~ ψ(ω l₀)` would be a nontrivial twin, i.e. `N₊ ≥ m+1`.
* `tube_twin_branch_point_not_fully_false`: the same, with `ψ` produced by
  `branch_root_inverse_data` from the branch normal form.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- The boundary trace and interior avoidance keep interior values off the boundary values. -/
theorem tube_twin_boundary_sep {X : ℂ → Fin 3 → ℝ} {γ : OrientationCircle → Fin 3 → ℝ}
    {σ : OrientationCircle → OrientationCircle} (trace : ∀ a, X (orientationRay a) = γ (σ a))
    (avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ a, X z ≠ γ a) :
    ∀ y ∈ sphere (0:ℂ) 1, ∀ x ∈ ball (0:ℂ) 1, X y ≠ X x := by
  intro y hy x hx heq
  have h := trace (planeOrientationDirection y)
  rw [tube_twin_sphere_ray hy] at h
  exact avoid x hx _ (heq.symm.trans h)

/-- The twin relation as a setoid on `ℂ`. -/
def tube_twin_setoid (X : ℂ → Fin 3 → ℝ) : Setoid ℂ where
  r a b := a = b ∨ tube_twin_rel X a b
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun e => Or.inl e.symm) (fun t => Or.inr t.symm),
    fun h₁ h₂ => by
      rcases h₁ with e₁ | t₁ <;> rcases h₂ with e₂ | t₂
      · exact Or.inl (e₁.trans e₂)
      · subst e₁; exact Or.inr t₂
      · subst e₂; exact Or.inr t₁
      · exact Or.inr (tube_twin_trans t₁ t₂)⟩

theorem tube_twin_setoid_iff {X : ℂ → Fin 3 → ℝ} {a b : ℂ} :
    tube_twin_setoid X a b ↔ a = b ∨ tube_twin_rel X a b := Iff.rfl

/-- **Twins carry the same orientation sign** of `Π ∘ X`. -/
theorem tube_twin_sign_eq {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (P : (Fin 3 → ℝ) →L[ℝ] ℂ) {x y : ℂ} (h : tube_twin_map X x y) :
    tube_twin_sign (fderiv ℝ (fun u => P (X u)) x) = tube_twin_sign (fderiv ℝ (fun u => P (X u)) y) := by
  obtain ⟨-, U, hU, τ, e, -, -, m, xτ, d⟩ := h
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hy : y ∈ ball (0:ℂ) 1 := by rw [← e]; exact (m hxU).1
  have dτ := tube_twin_differentiable_of_det (d x hxU)
  have dPX : DifferentiableAt ℝ (fun u => P (X u)) (τ x) := by
    rw [e]
    exact P.differentiableAt.comp y (tube_twin_analytic harm hy).differentiableAt
  have hloc : (fun u => P (X u)) ∘ τ =ᶠ[𝓝 x] fun u => P (X u) := by
    filter_upwards [hU] with u hu
    simp only [Function.comp_apply, xτ u hu]
  have hchain : fderiv ℝ (fun u => P (X u)) x =
      (fderiv ℝ (fun u => P (X u)) y).comp (fderiv ℝ τ x) := by
    rw [← hloc.fderiv_eq, fderiv_comp x dPX dτ, e]
  apply tube_twin_sign_eq_of_jacobian_pos_mul (c := planeRealJacobian (fderiv ℝ τ x))
  · rw [← complex_real_det_eq]
    exact d x hxU
  · rw [hchain, tube_twin_jacobian_comp]

/-- **Twin classes are trivial (`N₊ = 1`)**, under interior avoidance. -/
theorem tube_twin_trivial {X : ℂ → Fin 3 → ℝ} {γ : OrientationCircle → Fin 3 → ℝ}
    {σ : OrientationCircle → OrientationCircle} {d : ℤ}
    (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (γcont : Continuous γ) (γinj : Function.Injective γ) {γ' : ℝ → Fin 3 → ℝ}
    (γderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => γ s) (γ' t) t) (γimm : ∀ t : ℝ, γ' t ≠ 0)
    (σdeg : HasOrientationCircleDegree σ d) (hd : d = 1 ∨ d = -1)
    (trace : ∀ a, X (orientationRay a) = γ (σ a))
    (avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ a, X z ≠ γ a) {z z' : ℂ} (h : tube_twin_rel X z z') :
    z' = z := by
  classical
  have boundary := tube_twin_boundary_sep trace avoid
  have hz : z ∈ tube_twin_good X := h.1.1
  have nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y := by
    by_contra hc
    push Not at hc
    have hconst : X =ᶠ[𝓝 z] fun _ => X z := by
      filter_upwards [isOpen_ball.mem_nhds hz.1] with u hu
      exact hc u hu z hz.1
    have h0 : fderiv ℝ X z = 0 := by
      rw [hconst.fderiv_eq]
      simp
    have hinj := tube_twin_good_regular hz
    rw [h0] at hinj
    exact one_ne_zero (hinj (show (0 : ℂ →L[ℝ] (Fin 3 → ℝ)) 1 = (0 : ℂ →L[ℝ] (Fin 3 → ℝ)) 0 by simp))
  have good := tube_twin_good_open cont harm conf nonconstant boundary
  by_contra hne
  -- the common class size is at least two
  set N := {y | tube_twin_rel X z y}.ncard with hN
  have Tfin : {y | tube_twin_rel X z y}.Finite :=
    (tube_twin_fibre_finite cont harm boundary hz).subset
      fun y hy => ⟨(hy.1.value.2).1, hy.1.value.1⟩
  have N2 : 2 ≤ N := by
    have hsub : ({z, z'} : Set ℂ) ⊆ {y | tube_twin_rel X z y} := by
      intro y hy
      rcases hy with rfl | rfl
      · exact tube_twin_refl good hz
      · exact h
    have hle := Set.ncard_le_ncard hsub Tfin
    rwa [Set.ncard_pair (Ne.symm hne)] at hle
  have Nall : ∀ x ∈ tube_twin_good X, {y | tube_twin_rel X x y}.ncard = N := fun x hx =>
    tube_twin_card_const cont harm conf nonconstant boundary hx hz
  -- the projection and a generic value
  obtain ⟨P, q, ρ, ρpos, hq⟩ := tube_twin_space_projection γcont γinj γderiv γimm
  set f : ℂ → ℂ := fun u => P (X u) with hf
  have fan : ∀ u ∈ ball (0:ℂ) 1, AnalyticAt ℝ f u := fun u hu =>
    (P.analyticAt _).comp (tube_twin_analytic harm hu)
  have Ccount : (P '' (X '' tube_twin_branch X)).Countable :=
    ((tube_twin_branch_countable harm conf nonconstant).image _).image _
  obtain ⟨w, hw, hwC, hwreg⟩ := tube_twin_generic_value (P := f) (U := ball (0:ℂ) 1)
    (fun u hu => (fan u hu).differentiableAt) Ccount q ρpos
  obtain ⟨hwoff, hwdeg⟩ := hq w hw
  have offSphere : ∀ y ∈ sphere (0:ℂ) 1, f y ≠ w := by
    intro y hy hfy
    have ht := trace (planeOrientationDirection y)
    rw [tube_twin_sphere_ray hy] at ht
    exact hwoff _ (by rw [← ht]; exact hfy)
  -- the fibre over `w`
  set Zs := {u | u ∈ closedBall (0:ℂ) 1 ∧ f u = w} with hZs
  have Zball : ∀ u ∈ Zs, u ∈ ball (0:ℂ) 1 := by
    intro u hu
    rcases (mem_closedBall.mp hu.1).lt_or_eq with hlt | heq
    · exact mem_ball.mpr hlt
    · exact absurd hu.2 (offSphere u (mem_sphere.mpr heq))
  have Zgood : ∀ u ∈ Zs, u ∈ tube_twin_good X := by
    intro u hu
    refine ⟨Zball u hu, fun hmem => hwC ?_⟩
    rw [← hu.2]
    exact ⟨X u, hmem, rfl⟩
  have Zfin : Zs.Finite := by
    have hcomp : IsCompact Zs :=
      (isCompact_closedBall _ _).of_isClosed_subset
        ((P.continuous.comp_continuousOn cont).preimage_isClosed_of_isClosed isClosed_closedBall
          isClosed_singleton) (fun u hu => hu.1)
    apply hcomp.finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro u hu
    have hreg : Function.Injective (fderiv ℝ f u) :=
      tube_twin_injective_of_jacobian (hwreg u (Zball u hu) hu.2)
    obtain ⟨g, U, Uo, uU, -, left⟩ := smooth_local_left_inverse (fan u (Zball u hu)).contDiffAt hreg
    refine ⟨U, Uo, Subset.antisymm (fun v hv => ?_) (fun v hv => ?_)⟩
    · rw [mem_singleton_iff, ← left v hv.1, ← left u uU, hv.2.2, hu.2]
    · rw [mem_singleton_iff] at hv
      subst hv
      exact ⟨uU, hu⟩
  set Z := Zfin.toFinset with hZ
  have memZ : ∀ u, u ∈ Z ↔ u ∈ Zs := fun u => Zfin.mem_toFinset
  -- the signed count equals `deg σ`
  have count := tube_twin_signed_count (P := f) (P.continuous.comp_continuousOn cont) offSphere Z
    (fun u hu => by rw [memZ]; exact ⟨fun hfu => ⟨hu, hfu⟩, fun hu' => hu'.2⟩)
    (fun u hu => mem_ball_zero_iff.mp (Zball u ((memZ u).mp hu)))
    (fun u => fderiv ℝ f u)
    (fun u hu => (fan u (Zball u ((memZ u).mp hu))).differentiableAt.hasFDerivAt)
    (fun u hu => hwreg u (Zball u ((memZ u).mp hu)) ((memZ u).mp hu).2)
  have tdeg := tube_twin_trace_degree trace P σdeg hwdeg
  have hsum : ∑ u ∈ Z, tube_twin_sign (fderiv ℝ f u) = d := count.unique tdeg
  -- the count is a multiple of the class size
  have hdvd : (N : ℤ) ∣ ∑ u ∈ Z, tube_twin_sign (fderiv ℝ f u) := by
    rw [Finset.sum_partition (tube_twin_setoid X)]
    apply Finset.dvd_sum
    intro cls hcls
    obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hcls
    have hxZs := (memZ x).mp hxZ
    have hxW := Zgood x hxZs
    have key : ∀ t : Finset ℂ, (∀ y, y ∈ t ↔ tube_twin_rel X x y) →
        (∀ y ∈ t, tube_twin_sign (fderiv ℝ f y) = tube_twin_sign (fderiv ℝ f x)) →
        (N : ℤ) ∣ ∑ y ∈ t, tube_twin_sign (fderiv ℝ f y) := by
      intro t ht hsign
      rw [Finset.sum_congr rfl hsign, Finset.sum_const]
      have hc : t.card = N := by
        rw [← Nall x hxW, ← Set.ncard_coe_finset]
        congr 1
        ext y
        rw [Finset.mem_coe]
        exact ht y
      rw [hc, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have hmem : ∀ y, y ∈ Z → (Quotient.mk (tube_twin_setoid X) y = Quotient.mk (tube_twin_setoid X) x ↔
        tube_twin_rel X x y) := by
      intro y _
      rw [Quotient.eq, tube_twin_setoid_iff]
      constructor
      · rintro (hy | hy)
        · subst hy
          exact tube_twin_refl good hxW
        · exact hy.symm
      · exact fun hy => Or.inr hy.symm
    apply key
    · intro y
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hyZ, hy⟩
        exact (hmem y hyZ).mp hy
      · intro hy
        have hyZ : y ∈ Z := by
          rw [memZ]
          refine ⟨ball_subset_closedBall (hy.1.value.2).1, ?_⟩
          change P (X y) = w
          rw [hy.1.value.1]
          exact hxZs.2
        exact ⟨hyZ, (hmem y hyZ).mpr hy⟩
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact (tube_twin_sign_eq harm P ((hmem y hy.1).mp hy.2).1).symm
  rw [hsum] at hdvd
  have h1 : N = 1 := by
    rcases hd with rfl | rfl
    · exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd
    · exact_mod_cast Int.eq_one_of_dvd_one (by positivity) (dvd_neg.mp hdvd)
  omega

/-! ### Fully false branch points -/

theorem tube_twin_jacobian_rotation {c : ℂ} (hc : ‖c‖ = 1) :
    planeRealJacobian (c • ContinuousLinearMap.id ℝ ℂ) = 1 := by
  have hsq : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hc, one_pow]
  have h1 : (c • ContinuousLinearMap.id ℝ ℂ) 1 = c := by simp
  have hI : (c • ContinuousLinearMap.id ℝ ℂ) I = c * I := by simp
  unfold planeRealJacobian
  rw [h1, hI]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination hsq

/-- **A rotation symmetry of the inverse root chart gives twin maps.** -/
theorem tube_twin_rotation_map {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (good : IsOpen (tube_twin_good X)) {ε : ℝ} {ψ : ℂ → ℂ} {Lψ : ℂ → ℂ →L[ℝ] ℂ} {c : ℂ}
    (hc : ‖c‖ = 1) (ψcont : ContinuousOn ψ (ball 0 ε)) (ψinj : InjOn ψ (ball 0 ε))
    (ψderiv : ∀ l ∈ ball (0:ℂ) ε, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2)
    (ψball : ∀ l ∈ ball (0:ℂ) ε, ψ l ∈ ball (0:ℂ) 1)
    (sym : ∀ l ∈ ball (0:ℂ) ε, l ≠ 0 → X (ψ (c * l)) = X (ψ l))
    {l₀ : ℂ} (hl₀ : l₀ ∈ ball (0:ℂ) ε) (l₀0 : l₀ ≠ 0) (hW : ψ l₀ ∈ tube_twin_good X) :
    tube_twin_map X (ψ l₀) (ψ (c * l₀)) := by
  have c0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact zero_ne_one hc
  have hnorm : ∀ l : ℂ, ‖c * l‖ = ‖l‖ := fun l => by rw [norm_mul, hc, one_mul]
  have l₀pos : 0 < ‖l₀‖ := norm_pos_iff.mpr l₀0
  have l₀ε : ‖l₀‖ < ε := mem_ball_zero_iff.mp hl₀
  set ρ := min (‖l₀‖ / 2) (ε - ‖l₀‖) with hρ
  have ρpos : 0 < ρ := lt_min (by positivity) (by linarith)
  have ρ1 : ρ ≤ ‖l₀‖ / 2 := min_le_left _ _
  have ρ2 : ρ ≤ ε - ‖l₀‖ := min_le_right _ _
  have inS : ∀ l ∈ ball l₀ ρ, l ∈ ball (0:ℂ) ε ∧ l ≠ 0 := by
    intro l hl
    have hd : ‖l - l₀‖ < ρ := by rw [← dist_eq_norm]; exact hl
    have htri := norm_sub_norm_le l l₀
    refine ⟨mem_ball_zero_iff.mpr (by linarith), fun h0 => ?_⟩
    rw [h0, zero_sub, norm_neg] at hd
    linarith
  -- `ψ` is `1/2`-close to the identity on `ball l₀ ρ`
  have approx : ApproximatesLinearOn ψ ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (ball l₀ ρ) (1/2 : NNReal) := by
    intro a ha b hb
    have hder : ∀ x ∈ ball l₀ ρ, HasFDerivWithinAt (fun l => ψ l - l)
        (Lψ x - ContinuousLinearMap.id ℝ ℂ) (ball l₀ ρ) x := fun x hx =>
      ((ψderiv x (inS x hx).1 (inS x hx).2).1.sub (hasFDerivAt_id x)).hasFDerivWithinAt
    have hbound : ∀ x ∈ ball l₀ ρ, ‖Lψ x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
      intro x hx
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have := (ψderiv x (inS x hx).1 (inS x hx).2).2 v
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      linarith
    have mvt := (convex_ball l₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hb ha
    rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    have e : ψ a - ψ b - (a - b) = (ψ a - a) - (ψ b - b) := by ring
    rw [e]
    have h12 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [h12]
    exact mvt
  have hN : ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id]
  have hc' : Subsingleton ℂ ∨ (1/2 : NNReal) <
      ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [hN, inv_one]
    norm_num
  let e := approx.toOpenPartialHomeomorph ψ (ball l₀ ρ) hc' isOpen_ball
  have esrc : e.source = ball l₀ ρ :=
    ApproximatesLinearOn.toOpenPartialHomeomorph_source ψ (ball l₀ ρ) approx hc' isOpen_ball
  have ecoe : ∀ l, e l = ψ l := fun _ => rfl
  have l₀src : l₀ ∈ e.source := by rw [esrc]; exact mem_ball_self ρpos
  have hy₀ : ψ l₀ ∈ e.target := by rw [← ecoe]; exact e.map_source l₀src
  have symm_src : ∀ y ∈ e.target, e.symm y ∈ ball l₀ ρ := fun y hy => by
    rw [← esrc]; exact e.map_target hy
  have ψe : ∀ y ∈ e.target, ψ (e.symm y) = y := fun y hy => by
    rw [← ecoe]; exact e.right_inv hy
  have eψ : ∀ l ∈ ball l₀ ρ, e.symm (ψ l) = l := fun l hl => by
    rw [← ecoe]; exact e.left_inv (by rw [esrc]; exact hl)
  have cS : ∀ l ∈ ball l₀ ρ, c * l ∈ ball (0:ℂ) ε ∧ c * l ≠ 0 := fun l hl =>
    ⟨by rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.mp (inS l hl).1,
      mul_ne_zero c0 (inS l hl).2⟩
  set V := e.target ∩ tube_twin_good X with hV
  have Vo : IsOpen V := e.open_target.inter good
  have Vnhds : V ∈ 𝓝 (ψ l₀) := Vo.mem_nhds ⟨hy₀, hW⟩
  set τ : ℂ → ℂ := fun y => ψ (c * e.symm y) with hτ
  have Xτ : ∀ y ∈ V, X (τ y) = X y := by
    intro y hy
    have hl := symm_src y hy.1
    change X (ψ (c * e.symm y)) = X y
    rw [sym _ (inS _ hl).1 (inS _ hl).2, ψe y hy.1]
  have τW : ∀ y ∈ V, τ y ∈ tube_twin_good X := fun y hy =>
    tube_twin_good_of_eq (ψball _ (cS _ (symm_src y hy.1)).1) hy.2 (Xτ y hy)
  have τcont : ContinuousOn τ V := by
    have h1 : ContinuousOn e.symm V := e.continuousOn_symm.mono inter_subset_left
    have h2 : ContinuousOn (fun y => c * e.symm y) V := continuousOn_const.mul h1
    exact ψcont.comp h2 fun y hy => (cS _ (symm_src y hy.1)).1
  refine ⟨hW, V, Vnhds, τ, ?_, τcont, ?_, τW, Xτ, ?_⟩
  · change ψ (c * e.symm (ψ l₀)) = ψ (c * l₀)
    rw [eψ l₀ (mem_ball_self ρpos)]
  · intro a ha b hb hab
    have h1 := ψinj (cS _ (symm_src a ha.1)).1 (cS _ (symm_src b hb.1)).1 hab
    have h2 : e.symm a = e.symm b := mul_left_cancel₀ c0 h1
    rw [← ψe a ha.1, ← ψe b hb.1, h2]
  · intro y hy
    -- `τ` is differentiable at `y`: it agrees with `g ∘ X` near `y`
    have τyW := τW y hy
    obtain ⟨g, U', U'o, τyU', gan, gleft⟩ :=
      tube_twin_analytic_left_inverse (tube_twin_analytic harm τyW.1) (tube_twin_good_regular τyW)
    have τc : ContinuousAt τ y := τcont.continuousAt (Vo.mem_nhds hy)
    have hloc : τ =ᶠ[𝓝 y] fun u => g (X u) := by
      filter_upwards [τc.preimage_mem_nhds (U'o.mem_nhds τyU'), Vo.mem_nhds hy] with u hu hV'
      rw [← Xτ u hV']
      exact (gleft _ hu).symm
    have gXy : AnalyticAt ℝ g (X y) := by rw [← Xτ y hy]; exact gan
    have τd : DifferentiableAt ℝ τ y :=
      ((gXy.comp (tube_twin_analytic harm hy.2.1)).differentiableAt).congr_of_eventuallyEq hloc
    -- the chain rule along `τ ∘ ψ = ψ ∘ (c ·)`
    have hlS := symm_src y hy.1
    have hψl : ψ (e.symm y) = y := ψe y hy.1
    have Dψl := ψderiv (e.symm y) (inS _ hlS).1 (inS _ hlS).2
    have Dψcl := ψderiv (c * e.symm y) (cS _ hlS).1 (cS _ hlS).2
    have hmul : HasFDerivAt (fun u : ℂ => c * u) (c • ContinuousLinearMap.id ℝ ℂ) (e.symm y) :=
      (hasFDerivAt_id (𝕜 := ℝ) (e.symm y)).const_smul c
    have τd' : DifferentiableAt ℝ τ (ψ (e.symm y)) := by rw [hψl]; exact τd
    have h1 : HasFDerivAt (fun u => τ (ψ u)) ((fderiv ℝ τ (ψ (e.symm y))).comp (Lψ (e.symm y)))
        (e.symm y) := τd'.hasFDerivAt.comp (e.symm y) Dψl.1
    have h2 : HasFDerivAt (fun u => ψ (c * u)) ((Lψ (c * e.symm y)).comp
        (c • ContinuousLinearMap.id ℝ ℂ)) (e.symm y) := Dψcl.1.comp (e.symm y) hmul
    have heq : (fun u => τ (ψ u)) =ᶠ[𝓝 (e.symm y)] fun u => ψ (c * u) := by
      filter_upwards [isOpen_ball.mem_nhds hlS] with u hu
      change ψ (c * e.symm (ψ u)) = ψ (c * u)
      rw [eψ u hu]
    have hD := h1.unique (h2.congr_of_eventuallyEq heq)
    rw [hψl] at hD
    have hJ := congrArg planeRealJacobian hD
    rw [tube_twin_jacobian_comp, tube_twin_jacobian_comp, tube_twin_jacobian_rotation hc,
      mul_one] at hJ
    have J1 := tube_twin_jacobian_pos_of_near_id Dψl.2
    have J2 := tube_twin_jacobian_pos_of_near_id Dψcl.2
    rw [complex_real_det_eq]
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle J1.le
    linarith

/-- **No fully false branch points.** At a branch point of order `m ≥ 1` with inverse root
coordinate `ψ`, the sheet difference `D₁(l) = h(ψ l) - h(ψ(ω l))`, `ω = e^{2πi/(m+1)}`, is not
identically zero near `0`. -/
theorem tube_twin_not_fully_false {X : ℂ → Fin 3 → ℝ} {γ : OrientationCircle → Fin 3 → ℝ}
    {σ : OrientationCircle → OrientationCircle} {d : ℤ}
    (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (γcont : Continuous γ) (γinj : Function.Injective γ) {γ' : ℝ → Fin 3 → ℝ}
    (γderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => γ s) (γ' t) t) (γimm : ∀ t : ℝ, γ' t ≠ 0)
    (σdeg : HasOrientationCircleDegree σ d) (hd : d = 1 ∨ d = -1)
    (trace : ∀ a, X (orientationRay a) = γ (σ a))
    (avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ a, X z ≠ γ a)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0:ℂ) 1) {m : ℕ} (hm : 1 ≤ m) {p : Fin 3 → ℂ} (p0 : p ≠ 0)
    (nullp : ComplexNull p) {r : ℝ} {ψ : ℂ → ℂ} {Lψ : ℂ → ℂ →L[ℝ] ℂ} (r0 : 0 < r)
    (ψ0 : ψ 0 = z₀) (ψcont : ContinuousOn ψ (closedBall 0 r)) (ψinj : InjOn ψ (closedBall 0 r))
    (ψderiv : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2)
    (ψproj : ∀ l ∈ closedBall (0:ℂ) r,
      ((m:ℝ)+1) • nullFrameProjection p (X (ψ l) - X z₀) = l ^ (m+1)) :
    ¬ ∀ᶠ l in 𝓝[≠] (0:ℂ), branchHeight X z₀ (nullFrameNormal p) (ψ l) =
        branchHeight X z₀ (nullFrameNormal p) (ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * l)) := by
  intro ff
  set ϖ := exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) with hϖ
  have hprim : IsPrimitiveRoot ϖ (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  have ϖpow : ϖ ^ (m + 1) = 1 := hprim.pow_eq_one
  have ϖ1 : ϖ ≠ 1 := hprim.ne_one (by omega)
  have ϖnorm : ‖ϖ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ϖ) (Nat.succ_ne_zero m)).mp
    (by rw [← norm_pow, ϖpow, norm_one])
  have ϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h, norm_zero] at ϖnorm
    exact zero_ne_one ϖnorm
  have boundary := tube_twin_boundary_sep trace avoid
  obtain ⟨ε₁, ε₁pos, hε₁⟩ : ∃ ε₁ > 0, ∀ l : ℂ, l ≠ 0 → ‖l‖ < ε₁ →
      branchHeight X z₀ (nullFrameNormal p) (ψ l) =
        branchHeight X z₀ (nullFrameNormal p) (ψ (ϖ * l)) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ff
    obtain ⟨ε, εpos, hε⟩ := ff
    exact ⟨ε, εpos, fun l hl hlε => hε (by rw [dist_zero_right]; exact hlε) hl⟩
  have ψc0 : ∀ᶠ l in 𝓝 (0:ℂ), ψ l ∈ ball (0:ℂ) 1 := by
    have hc := ψcont.continuousAt (closedBall_mem_nhds 0 r0)
    exact hc.preimage_mem_nhds (by rw [ψ0]; exact isOpen_ball.mem_nhds hz₀)
  obtain ⟨ε₂, ε₂pos, hε₂⟩ := Metric.eventually_nhds_iff.mp ψc0
  set ε := min (min ε₁ ε₂) r with hε
  have εpos : 0 < ε := lt_min (lt_min ε₁pos ε₂pos) r0
  have εr : ε ≤ r := min_le_right _ _
  have ε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have ballsub : ∀ l ∈ ball (0:ℂ) ε, l ∈ closedBall (0:ℂ) r ∧ l ∈ ball (0:ℂ) r := by
    intro l hl
    have hl' := mem_ball_zero_iff.mp hl
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
  have ψball : ∀ l ∈ ball (0:ℂ) ε, ψ l ∈ ball (0:ℂ) 1 := fun l hl =>
    hε₂ (by rw [dist_zero_right]; linarith [mem_ball_zero_iff.mp hl])
  have rot : ∀ l ∈ ball (0:ℂ) ε, ϖ * l ∈ ball (0:ℂ) ε := fun l hl => by
    rw [mem_ball_zero_iff, norm_mul, ϖnorm, one_mul]
    exact mem_ball_zero_iff.mp hl
  -- the symmetry `X ∘ ψ ∘ (ϖ ·) = X ∘ ψ`
  have symm1 : ∀ l ∈ ball (0:ℂ) ε, l ≠ 0 → X (ψ (ϖ * l)) = X (ψ l) := by
    intro l hl l0
    have hlr := ballsub l hl
    have hϖlr := ballsub _ (rot l hl)
    have hh := hε₁ l l0 (lt_of_lt_of_le (mem_ball_zero_iff.mp hl) ε1)
    have proj : nullFrameProjection p (X (ψ (ϖ * l)) - X (ψ l)) = 0 := by
      have e1 := ψproj l hlr.1
      have e2 := ψproj (ϖ * l) hϖlr.1
      rw [mul_pow ϖ l (m + 1), ϖpow, one_mul] at e2
      have hsm : ((m:ℝ)+1) • nullFrameProjection p (X (ψ (ϖ * l)) - X (ψ l)) = 0 := by
        rw [show X (ψ (ϖ * l)) - X (ψ l) = (X (ψ (ϖ * l)) - X z₀) - (X (ψ l) - X z₀) by abel,
          map_sub, smul_sub, e1, e2, sub_self]
      exact (smul_eq_zero.mp hsm).resolve_left (by positivity)
    have height : ∑ j, nullFrameNormal p j * (X (ψ (ϖ * l)) - X (ψ l)) j = 0 := by
      unfold branchHeight at hh
      have hsplit : ∑ j, nullFrameNormal p j * (X (ψ (ϖ * l)) - X (ψ l)) j =
          (∑ j, nullFrameNormal p j * (X (ψ (ϖ * l)) j - X z₀ j)) -
            ∑ j, nullFrameNormal p j * (X (ψ l) j - X z₀ j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply]
        ring
      rw [hsplit, ← hh, sub_self]
    exact sub_eq_zero.mp (nullFrame_injective nullp p0 proj height)
  have symm2 : ∀ l ∈ ball (0:ℂ) ε, l ≠ 0 → X (ψ (ϖ⁻¹ * l)) = X (ψ l) := by
    intro l hl l0
    have hl' : ϖ⁻¹ * l ∈ ball (0:ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, ϖnorm, inv_one, one_mul]
      exact mem_ball_zero_iff.mp hl
    have h := symm1 (ϖ⁻¹ * l) hl' (mul_ne_zero (inv_ne_zero ϖ0) l0)
    rw [← mul_assoc, mul_inv_cancel₀ ϖ0, one_mul] at h
    exact h.symm
  -- nonconstancy
  have hhalf : ((ε / 2 : ℝ) : ℂ) ∈ ball (0:ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hhalf0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y := by
    refine ⟨ψ ((ε / 2 : ℝ) : ℂ), ψball _ hhalf, z₀, hz₀, fun heq => ?_⟩
    have hp := ψproj _ (ballsub _ hhalf).1
    rw [heq, sub_self, map_zero, smul_zero] at hp
    exact pow_ne_zero _ hhalf0 hp.symm
  have good := tube_twin_good_open cont harm conf nonconstant boundary
  -- a good point on the chart
  have Scount := tube_twin_bad_countable harm conf nonconstant
  have Acount : {l | l ∈ ball (0:ℂ) ε ∧
      ψ l ∈ {z | z ∈ ball (0:ℂ) 1 ∧ z ∉ tube_twin_good X}}.Countable :=
    Set.MapsTo.countable_of_injOn (fun l hl => hl.2) (ψinj.mono fun l hl => (ballsub l hl.1).1)
      Scount
  obtain ⟨l₀, hl₀ball, hl₀good⟩ := (((countable_singleton (0:ℂ)).union Acount).dense_compl ℝ
    ).inter_open_nonempty (ball (0:ℂ) ε) isOpen_ball ⟨0, mem_ball_self εpos⟩
  have l₀0 : l₀ ≠ 0 := fun h => hl₀good (Or.inl h)
  have hW : ψ l₀ ∈ tube_twin_good X := by
    by_contra hn
    exact hl₀good (Or.inr ⟨hl₀ball, ψball l₀ hl₀ball, hn⟩)
  have hl₁ball := rot l₀ hl₀ball
  have l₁0 : ϖ * l₀ ≠ 0 := mul_ne_zero ϖ0 l₀0
  have hW₁ : ψ (ϖ * l₀) ∈ tube_twin_good X :=
    tube_twin_good_of_eq (ψball _ hl₁ball) hW (symm1 l₀ hl₀ball l₀0)
  have ψcont' : ContinuousOn ψ (ball 0 ε) := ψcont.mono fun l hl => (ballsub l hl).1
  have ψinj' : InjOn ψ (ball 0 ε) := ψinj.mono fun l hl => (ballsub l hl).1
  have ψderiv' : ∀ l ∈ ball (0:ℂ) ε, l ≠ 0 →
      HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2 :=
    fun l hl l0 => ψderiv l (ballsub l hl).2 l0
  have t1 := tube_twin_rotation_map harm good ϖnorm ψcont' ψinj' ψderiv' ψball symm1 hl₀ball
    l₀0 hW
  have t2 := tube_twin_rotation_map harm good (c := ϖ⁻¹) (by rw [norm_inv, ϖnorm, inv_one])
    ψcont' ψinj' ψderiv' ψball symm2 hl₁ball l₁0 hW₁
  rw [← mul_assoc, inv_mul_cancel₀ ϖ0, one_mul] at t2
  have heq := tube_twin_trivial cont harm conf γcont γinj γderiv γimm σdeg hd trace avoid
    ⟨t1, t2⟩
  have hsame := ψinj' hl₁ball hl₀ball heq
  exact ϖ1 (mul_right_cancel₀ l₀0 (hsame.trans (one_mul l₀).symm))

/-- **No fully false branch points, from the branch normal form.** With the inverse root
coordinate of `branch_root_inverse_data`, the sheet difference `D₁` is not identically zero. -/
theorem tube_twin_branch_point_not_fully_false {X : ℂ → Fin 3 → ℝ}
    {γ : OrientationCircle → Fin 3 → ℝ} {σ : OrientationCircle → OrientationCircle} {d : ℤ}
    (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (γcont : Continuous γ) (γinj : Function.Injective γ) {γ' : ℝ → Fin 3 → ℝ}
    (γderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => γ s) (γ' t) t) (γimm : ∀ t : ℝ, γ' t ≠ 0)
    (σdeg : HasOrientationCircleDegree σ d) (hd : d = 1 ∨ d = -1)
    (trace : ∀ a, X (orientationRay a) = γ (σ a))
    (avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ a, X z ≠ γ a)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0:ℂ) 1) {m : ℕ} (hm : 1 ≤ m) {Ψ : ℂ → Fin 3 → ℂ}
    (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0) (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ), 0 < r ∧ ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧
      InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m (ψ l) = l) ∧
      ¬ ∀ᶠ l in 𝓝[≠] (0:ℂ), branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ l) =
        branchHeight X z₀ (nullFrameNormal (Ψ z₀))
          (ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * l)) := by
  have harmNear : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz₀) fun z hz => harm z hz
  obtain ⟨r, ψ, Lψ, r0, ψ0, ψc, ψi, -, ψd, -, -, ψp, ψroot, -⟩ :=
    branch_root_inverse_data harmNear anΨ Ψ0 nullΨ fac
  exact ⟨r, ψ, r0, ψ0, ψc, ψi, ψroot, tube_twin_not_fully_false cont harm conf γcont γinj γderiv
    γimm σdeg hd trace avoid hz₀ hm Ψ0 nullΨ r0 ψ0 ψc ψi ψd ψp⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_twin_boundary_sep
#print axioms TwoAxisHelicoid.tube_twin_sign_eq
#print axioms TwoAxisHelicoid.tube_twin_trivial
#print axioms TwoAxisHelicoid.tube_twin_rotation_map
#print axioms TwoAxisHelicoid.tube_twin_not_fully_false
#print axioms TwoAxisHelicoid.tube_twin_branch_point_not_fully_false
