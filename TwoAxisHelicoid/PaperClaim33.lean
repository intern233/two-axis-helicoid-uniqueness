import TwoAxisHelicoid.PaperStandardPosition

/-!
# Claim 3.3 (`lem:graph-end-invariance` internal Claim)

Literal formalization of Claim 3.3(1) and Claim 3.3(2) from `reference/main_sysv2.tex`:
any Euclidean isometry `V` mapping `H_p` onto `H_{p'}` satisfies `|p'| = |p|`, induces
an explicit affine parameter map `ι_V(r, θ) = (ε₁ r, ε₂ θ + ϑ₁)` with signs
`ε₁, ε₂, ε₃ ∈ {1, -1}` satisfying `V ∘ H_p = H_{p'} ∘ ι_V`, `DV ∘ N_p = ε₃ N_{p'} ∘ ι_V`,
induced-metric isometry, and literal `C¹` graph-end transfer `(V(K₁), ι_V(W₁), ε₃ u₁ ∘ ι_V⁻¹)`
with exact gradient-norm equality `|∇u₁'| ∘ ι_V = |∇u₁|`.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The induced helicoid metric `dr² + (r² + p²) dθ²` at `b = (r, θ)` applied to two
tangent vectors `v, w ∈ ℝ²` (Definition-Lemma `deflem:helicoid`(2)). -/
def helicoidInducedMetric (p : ℝ) (b v w : ℝ × ℝ) : ℝ :=
  v.1 * w.1 + (b.1 ^ 2 + p ^ 2) * (v.2 * w.2)

/-- **Claim 3.3(1)**: any Euclidean isometry `V` carrying `H_p` onto `H_{p'}` (`p, p' ≠ 0`)
has linear part `DV ∈ O(3)` with `V(x) = DV(x) + V(0)`, satisfies `|p'| = |p|`, and admits
`ε₁, ε₂, ε₃ ∈ {1, -1}` and `ϑ₁ ∈ ℝ` such that `ι_V(r, θ) = (ε₁ r, ε₂ θ + ϑ₁)` satisfies
`V ∘ H_p = H_{p'} ∘ ι_V`, `DV ∘ N_p = ε₃ N_{p'} ∘ ι_V`, and is an isometry of the induced
metrics `dr² + (r² + p²) dθ²` and `dr² + (r² + p'²) dθ²`. -/
theorem paper_claim_3_3_part_1 (V : E3 ≃ᵢ E3) {p p' : ℝ} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hVH : V '' helicoidSurface p = helicoidSurface p') :
    ∃ (DV : E3 ≃ₗᵢ[ℝ] E3) (ε₁ ε₂ ε₃ ϑ₁ : ℝ),
      (∀ x : E3, V x = DV x + V 0) ∧
      |p'| = |p| ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ (ε₃ = 1 ∨ ε₃ = -1) ∧
      let ιV : ℝ × ℝ → ℝ × ℝ := fun b => (ε₁ * b.1, ε₂ * b.2 + ϑ₁)
      (∀ b : ℝ × ℝ, V (helicoidMap p b) = helicoidMap p' (ιV b)) ∧
      (∀ b : ℝ × ℝ, DV (helicoidNormal p b) = ε₃ • helicoidNormal p' (ιV b)) ∧
      (∀ b v w : ℝ × ℝ,
        helicoidInducedMetric p' (ιV b) (ε₁ * v.1, ε₂ * v.2) (ε₁ * w.1, ε₂ * w.2) =
          helicoidInducedMetric p b v w) := by
  have hax : V '' x3Axis = x3Axis := helicoid_isometry_axis hp' hp V hVH
  obtain ⟨β, ε, δ, b, hε, hδ, hf⟩ := isometry_fix_x3 V hax
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  -- Linear part DV of V via V(x) - V(0)
  let DV_fun : E3 → E3 := fun x => V x - V 0
  have hV0 : WithLp.ofLp (V 0) = ![0, 0, b] := by
    have h0 : (0 : E3) = coordinateToEuclidean ![0, 0, 0] := by
      apply WithLp.ofLp_injective; ext j; fin_cases j <;> rfl
    rw [h0, hf]; ext j; fin_cases j <;> simp
  have hDV_coord (v : Fin 3 → ℝ) :
      WithLp.ofLp (DV_fun (coordinateToEuclidean v)) =
        ![Real.cos β * v 0 - ε * Real.sin β * v 1,
          Real.sin β * v 0 + ε * Real.cos β * v 1, δ * v 2] := by
    change WithLp.ofLp (V (coordinateToEuclidean v) - V 0) = _
    rw [show WithLp.ofLp (V (coordinateToEuclidean v) - V 0) =
      WithLp.ofLp (V (coordinateToEuclidean v)) - WithLp.ofLp (V 0) from rfl, hf, hV0]
    ext j; fin_cases j <;> simp
  have hDV_add (x y : E3) : DV_fun (x + y) = DV_fun x + DV_fun y := by
    apply WithLp.ofLp_injective
    have hx := hDV_coord (WithLp.ofLp x)
    have hy := hDV_coord (WithLp.ofLp y)
    have hxy := hDV_coord (WithLp.ofLp (x + y))
    rw [coord_ofLp] at hx hy hxy
    change WithLp.ofLp (DV_fun (x + y)) = WithLp.ofLp (DV_fun x) + WithLp.ofLp (DV_fun y)
    rw [hx, hy, hxy]
    ext j; fin_cases j <;> simp <;> ring
  have hDV_smul (c : ℝ) (x : E3) : DV_fun (c • x) = c • DV_fun x := by
    apply WithLp.ofLp_injective
    have hx := hDV_coord (WithLp.ofLp x)
    have hcx := hDV_coord (WithLp.ofLp (c • x))
    rw [coord_ofLp] at hx hcx
    change WithLp.ofLp (DV_fun (c • x)) = c • WithLp.ofLp (DV_fun x)
    rw [hx, hcx]
    ext j; fin_cases j <;> simp <;> ring
  have hDV_norm (x : E3) : ‖DV_fun x‖ = ‖x‖ := by
    change ‖V x - V 0‖ = ‖x‖
    rw [← dist_eq_norm, V.dist_eq, dist_zero_right]
  let DV_lin : E3 →ₗ[ℝ] E3 := ⟨⟨DV_fun, hDV_add⟩, hDV_smul⟩
  let DV_li : E3 →ₗᵢ[ℝ] E3 := ⟨DV_lin, hDV_norm⟩
  let DV : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.ofSurjective DV_li (by
    intro y
    refine ⟨V.symm (y + V 0), ?_⟩
    change V (V.symm (y + V 0)) - V 0 = y
    rw [V.apply_symm_apply, add_sub_cancel_right])
  -- Prove p' = δ * ε * p and b / p' - β ∈ π ℤ
  have hsin_all (θ : ℝ) : Real.sin ((δ * p * θ + b) / p' - (β + ε * θ)) = 0 := by
    have hmem : V (helicoidMap p (1, θ)) ∈ helicoidSurface p' :=
      hVH ▸ mem_image_of_mem V ⟨(1, θ), rfl⟩
    obtain ⟨⟨r', θ'⟩, hpt⟩ := hmem
    have hcs1 : Real.cos (β + ε * θ) = Real.cos β * Real.cos θ - ε * Real.sin β * Real.sin θ := by
      rcases hε with rfl | rfl <;> simp [Real.cos_add]
    have hcs2 : Real.sin (β + ε * θ) = Real.sin β * Real.cos θ + ε * Real.cos β * Real.sin θ := by
      rcases hε with rfl | rfl <;> simp [Real.sin_add]
    have hc := congrArg WithLp.ofLp hpt
    simp only [helicoidMap, ofLp_coord] at hc
    rw [hf] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul] at h0 h1 h2
    have hθ' : θ' = (δ * p * θ + b) / p' := by
      rw [eq_div_iff hp']; linarith
    have hr'2 : r' ^ 2 = 1 := by
      have hsq : (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 =
          (Real.cos (β + ε * θ)) ^ 2 + (Real.sin (β + ε * θ)) ^ 2 := by
        rw [h0, h1, hcs1, hcs2]
      have hl : (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 = r' ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ']
      have hr : (Real.cos (β + ε * θ)) ^ 2 + (Real.sin (β + ε * θ)) ^ 2 = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (β + ε * θ)]
      linarith
    have hr'ne : r' ≠ 0 := by intro h; rw [h] at hr'2; norm_num at hr'2
    have hmul : r' * Real.sin (θ' - (β + ε * θ)) = 0 := by
      rw [Real.sin_sub]
      calc r' * (Real.sin θ' * Real.cos (β + ε * θ) - Real.cos θ' * Real.sin (β + ε * θ))
          = (r' * Real.sin θ') * Real.cos (β + ε * θ) - (r' * Real.cos θ') * Real.sin (β + ε * θ) := by ring
        _ = Real.sin (β + ε * θ) * Real.cos (β + ε * θ) - Real.cos (β + ε * θ) * Real.sin (β + ε * θ) := by
          rw [h0, h1, hcs1, hcs2]
        _ = 0 := by ring
    rw [← hθ']
    exact (mul_eq_zero.mp hmul).resolve_left hr'ne
  -- Differentiate θ ↦ sin((δ p / p' - ε) θ + (b / p' - β)) = 0 at θ = 0
  have hslope : δ * p / p' - ε = 0 := by
    let α := δ * p / p' - ε
    let c0 := b / p' - β
    have hg (θ : ℝ) : (δ * p * θ + b) / p' - (β + ε * θ) = α * θ + c0 := by
      dsimp only [α, c0]; field_simp; ring
    have hd1 : HasDerivAt (fun θ : ℝ => Real.sin (α * θ + c0)) (Real.cos (α * 0 + c0) * α) 0 := by
      have hl : HasDerivAt (fun θ : ℝ => α * θ + c0) α 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul α |>.add_const c0
      simpa [mul_comm] using hl.sin
    have hd2 : HasDerivAt (fun θ : ℝ => Real.sin (α * θ + c0)) 0 0 := by
      have hcon : (fun θ : ℝ => Real.sin (α * θ + c0)) = fun _ => (0 : ℝ) := by
        funext θ; rw [← hg θ]; exact hsin_all θ
      rw [hcon]; exact hasDerivAt_const 0 0
    have hprod : Real.cos (α * 0 + c0) * α = 0 := hd1.unique hd2
    have hsin0 : Real.sin (α * 0 + c0) = 0 := by rw [← hg 0]; exact hsin_all 0
    have hcos_ne : Real.cos (α * 0 + c0) ≠ 0 := by
      intro h0; have := Real.sin_sq_add_cos_sq (α * 0 + c0); rw [hsin0, h0] at this; norm_num at this
    exact (mul_eq_zero.mp hprod).resolve_left hcos_ne
  have hp'_eq : p' = δ * ε * p := by
    have h1 : δ * p / p' = ε := sub_eq_zero.mp hslope
    have h2 : δ * p = ε * p' := (div_eq_iff hp').mp h1
    calc p' = (ε * ε) * p' := by rw [hε2, one_mul]
      _ = ε * (ε * p') := by ring
      _ = ε * (δ * p) := by rw [← h2]
      _ = δ * ε * p := by ring
  have habs_p : |p'| = |p| := by
    rw [hp'_eq, abs_mul, abs_mul]
    rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  have hsin_c0 : Real.sin (b / p' - β) = 0 := by
    have h0 := hsin_all 0; simpa using h0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_c0
  have hb_eq : b = p' * (β + k * Real.pi) := by
    have h1 : b / p' = β + k * Real.pi := by linarith
    have h2 := (div_eq_iff hp').mp h1
    linarith
  have hsin_k : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
  obtain ⟨ε₁, hcos_k, hε₁⟩ : ∃ ε₁ : ℝ, Real.cos (k * Real.pi) = ε₁ ∧ (ε₁ = 1 ∨ ε₁ = -1) :=
    ⟨_, rfl, mul_self_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq (k * Real.pi)])⟩
  have hε₁2 : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  let ε₃ : ℝ := δ * ε₁
  have hε₃ : ε₃ = 1 ∨ ε₃ = -1 := by
    dsimp only [ε₃]; rcases hδ with rfl | rfl <;> rcases hε₁ with rfl | rfl <;> simp
  let ϑ₁ : ℝ := β + k * Real.pi
  refine ⟨DV, ε₁, ε, ε₃, ϑ₁, fun x => (sub_add_cancel (V x) (V 0)).symm,
    habs_p, hε₁, hε, hε₃, ?_, ?_, ?_⟩
  · -- V (H_p b) = H_{p'} (ι_V b)
    rintro ⟨r, θ⟩
    apply WithLp.ofLp_injective
    simp only [helicoidMap]
    rw [hf, ofLp_coord]
    have hcs1 : Real.cos (ε * θ + ϑ₁) = ε₁ * (Real.cos β * Real.cos θ - ε * Real.sin β * Real.sin θ) := by
      have he : ε * θ + ϑ₁ = (β + ε * θ) + k * Real.pi := by dsimp only [ϑ₁]; ring
      rw [he, Real.cos_add, hcos_k, hsin_k]
      rcases hε with rfl | rfl <;> simp [Real.cos_add] <;> ring
    have hcs2 : Real.sin (ε * θ + ϑ₁) = ε₁ * (Real.sin β * Real.cos θ + ε * Real.cos β * Real.sin θ) := by
      have he : ε * θ + ϑ₁ = (β + ε * θ) + k * Real.pi := by dsimp only [ϑ₁]; ring
      rw [he, Real.sin_add, hcos_k, hsin_k]
      rcases hε with rfl | rfl <;> simp [Real.sin_add] <;> ring
    ext j; fin_cases j
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hcs1]
      linear_combination -(r * (Real.cos β * Real.cos θ - ε * Real.sin β * Real.sin θ)) * hε₁2
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hcs2]
      linear_combination -(r * (Real.sin β * Real.cos θ + ε * Real.cos β * Real.sin θ)) * hε₁2
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      dsimp only [ϑ₁]
      rw [hb_eq, hp'_eq]
      linear_combination -(δ * p * θ) * hε2
  · -- DV (N_p b) = ε₃ • N_{p'} (ι_V b)
    rintro ⟨r, θ⟩
    apply WithLp.ofLp_injective
    change WithLp.ofLp (DV_fun (helicoidNormal p (r, θ))) =
      WithLp.ofLp (ε₃ • helicoidNormal p' (ε₁ * r, ε * θ + ϑ₁))
    simp only [helicoidNormal]
    rw [hDV_smul, show WithLp.ofLp ((Real.sqrt (r ^ 2 + p ^ 2))⁻¹ •
      DV_fun (coordinateToEuclidean ![p * Real.sin θ, -(p * Real.cos θ), r])) =
      (Real.sqrt (r ^ 2 + p ^ 2))⁻¹ • WithLp.ofLp (DV_fun (coordinateToEuclidean
        ![p * Real.sin θ, -(p * Real.cos θ), r])) from rfl, hDV_coord]
    have hsq : (ε₁ * r) ^ 2 + p' ^ 2 = r ^ 2 + p ^ 2 := by
      rw [hp'_eq]
      rcases hε₁ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> ring
    rw [hsq]
    have hcs1 : Real.cos (ε * θ + ϑ₁) = ε₁ * (Real.cos β * Real.cos θ - ε * Real.sin β * Real.sin θ) := by
      have he : ε * θ + ϑ₁ = (β + ε * θ) + k * Real.pi := by dsimp only [ϑ₁]; ring
      rw [he, Real.cos_add, hcos_k, hsin_k]
      rcases hε with rfl | rfl <;> simp [Real.cos_add] <;> ring
    have hcs2 : Real.sin (ε * θ + ϑ₁) = ε₁ * (Real.sin β * Real.cos θ + ε * Real.cos β * Real.sin θ) := by
      have he : ε * θ + ϑ₁ = (β + ε * θ) + k * Real.pi := by dsimp only [ϑ₁]; ring
      rw [he, Real.sin_add, hcos_k, hsin_k]
      rcases hε with rfl | rfl <;> simp [Real.sin_add] <;> ring
    change _ = ε₃ • ((Real.sqrt (r ^ 2 + p ^ 2))⁻¹ •
      ![p' * Real.sin (ε * θ + ϑ₁), -(p' * Real.cos (ε * θ + ϑ₁)), ε₁ * r])
    ext j; fin_cases j
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hcs2]
      dsimp only [ε₃]; rw [hp'_eq]
      rcases hε₁ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hcs1]
      dsimp only [ε₃]; rw [hp'_eq]
      rcases hε₁ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      dsimp only [ε₃]
      rcases hε₁ with rfl | rfl <;> rcases hδ with rfl | rfl <;> ring
  · -- Induced metric isometry
    intro c v w
    unfold helicoidInducedMetric
    rw [hp'_eq]
    rcases hε₁ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> ring

/-- **Claim 3.3(2)**: given `K₁, W₁, u₁` as in Definition `defn:graph-end` for `M₁` and `H_p`,
and `(DV, ε₁, ε₂, ε₃, ϑ₁)` from Claim 3.3(1), the explicit transferred data
`(V(K₁), ι_V(W₁), u₁')` with `u₁' = ε₃ u₁ ∘ ι_V⁻¹` satisfy Definition `defn:graph-end` for
`V(M₁)` and `H_{p'}`, and satisfy the exact gradient equality `|∇u₁'| ∘ ι_V = |∇u₁|` on `W₁`. -/
theorem paper_claim_3_3_part_2 (V : E3 ≃ᵢ E3) (DV : E3 ≃ₗᵢ[ℝ] E3)
    {p p' ε₁ ε₂ ε₃ ϑ₁ : ℝ}
    (hDV : ∀ x : E3, V x = DV x + V 0)
    (habs : |p'| = |p|)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hH : ∀ b : ℝ × ℝ, V (helicoidMap p b) = helicoidMap p' (ε₁ * b.1, ε₂ * b.2 + ϑ₁))
    (hN : ∀ b : ℝ × ℝ, DV (helicoidNormal p b) = ε₃ • helicoidNormal p' (ε₁ * b.1, ε₂ * b.2 + ϑ₁))
    {M₁ K₁ : Set E3} {W₁ : Set (ℝ × ℝ)} {u₁ : ℝ × ℝ → ℝ}
    (hK₁ : IsCompact K₁) (hK₁M : K₁ ⊆ M₁) (hW₁o : IsOpen W₁) (hW₁c : IsCompact W₁ᶜ)
    (hu₁ : ContDiffOn ℝ 1 u₁ W₁)
    (he₁ : ∃ e : W₁ ≃ₜ (M₁ \ K₁ : Set E3),
      ∀ b : W₁, (e b : E3) = helicoidMap p b + u₁ b • helicoidNormal p b)
    (hdec₁ : Tendsto (fun b => |u₁ b| + helicoidGradNorm p u₁ b) (cobounded (ℝ × ℝ) ⊓ 𝓟 W₁) (𝓝 0)) :
    let ιV : ℝ × ℝ → ℝ × ℝ := fun b => (ε₁ * b.1, ε₂ * b.2 + ϑ₁)
    let ιV_inv : ℝ × ℝ → ℝ × ℝ := fun b' => (ε₁ * b'.1, ε₂ * (b'.2 - ϑ₁))
    let u₁' : ℝ × ℝ → ℝ := fun b' => ε₃ * u₁ (ιV_inv b')
    IsCompact (V '' K₁) ∧ V '' K₁ ⊆ V '' M₁ ∧ IsOpen (ιV '' W₁) ∧ IsCompact (ιV '' W₁)ᶜ ∧
      ContDiffOn ℝ 1 u₁' (ιV '' W₁) ∧
      (∃ e' : (ιV '' W₁ : Set (ℝ × ℝ)) ≃ₜ (V '' M₁ \ V '' K₁ : Set E3),
        ∀ b' : (ιV '' W₁ : Set (ℝ × ℝ)),
          (e' b' : E3) = helicoidMap p' b' + u₁' b' • helicoidNormal p' b') ∧
      (∀ b ∈ W₁, helicoidGradNorm p' u₁' (ιV b) = helicoidGradNorm p u₁ b) ∧
      Tendsto (fun b' => |u₁' b'| + helicoidGradNorm p' u₁' b')
        (cobounded (ℝ × ℝ) ⊓ 𝓟 (ιV '' W₁)) (𝓝 0) := by
  have hε₁2 : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε₂2 : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hε₃2 : ε₃ * ε₃ = 1 := by rcases hε₃ with rfl | rfl <;> norm_num
  have hp2 : p' ^ 2 = p ^ 2 := by rw [← sq_abs p', ← sq_abs p, habs]
  let ιV : ℝ × ℝ → ℝ × ℝ := fun b => (ε₁ * b.1, ε₂ * b.2 + ϑ₁)
  let ιV_inv : ℝ × ℝ → ℝ × ℝ := fun b' => (ε₁ * b'.1, ε₂ * (b'.2 - ϑ₁))
  let u₁' : ℝ × ℝ → ℝ := fun b' => ε₃ * u₁ (ιV_inv b')
  have h_inv_left (b : ℝ × ℝ) : ιV_inv (ιV b) = b := by
    ext
    · dsimp only [ιV, ιV_inv]; linear_combination b.1 * hε₁2
    · dsimp only [ιV, ιV_inv]; linear_combination b.2 * hε₂2
  have h_inv_right (b' : ℝ × ℝ) : ιV (ιV_inv b') = b' := by
    ext
    · dsimp only [ιV, ιV_inv]; linear_combination b'.1 * hε₁2
    · dsimp only [ιV, ιV_inv]; linear_combination (b'.2 - ϑ₁) * hε₂2
  let A_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ε₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA_inv (b' : ℝ × ℝ) : A_inv b' = (ε₁ * b'.1, ε₂ * b'.2) := by simp [A_inv]
  have hιV_inv_aff (b' : ℝ × ℝ) : ιV_inv b' = A_inv b' + (0, -(ε₂ * ϑ₁)) := by
    rw [hA_inv]; ext <;> simp only [ιV_inv, Prod.fst_add, Prod.snd_add] <;> ring
  have cιV : Continuous ιV :=
    (continuous_const.mul continuous_fst).prodMk ((continuous_const.mul continuous_snd).add continuous_const)
  have cιV_inv : Continuous ιV_inv :=
    (continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have hW_pre : ιV '' W₁ = ιV_inv ⁻¹' W₁ := by
    ext b'
    constructor
    · rintro ⟨b, hb, rfl⟩; change ιV_inv (ιV b) ∈ W₁; rw [h_inv_left]; exact hb
    · intro hb'; exact ⟨ιV_inv b', hb', h_inv_right b'⟩
  have hWo' : IsOpen (ιV '' W₁) := by rw [hW_pre]; exact hW₁o.preimage cιV_inv
  have hWc' : IsCompact (ιV '' W₁)ᶜ := by
    have : (ιV '' W₁)ᶜ = ιV '' W₁ᶜ := by
      ext b'
      constructor
      · intro hb'; refine ⟨ιV_inv b', fun h => hb' ⟨ιV_inv b', h, h_inv_right b'⟩, h_inv_right b'⟩
      · rintro ⟨b, hb, rfl⟩ ⟨b₀, hb₀, heq⟩
        have : b₀ = b := by rw [← h_inv_left b₀, heq, h_inv_left]
        exact hb (this ▸ hb₀)
    rw [this]; exact hW₁c.image cιV
  have hu₁'_smooth : ContDiffOn ℝ 1 u₁' (ιV '' W₁) := by
    have haff : ContDiffOn ℝ 1 ιV_inv (ιV '' W₁) := by
      have : ιV_inv = fun b' => A_inv b' + (0, -(ε₂ * ϑ₁)) := funext hιV_inv_aff
      rw [this]
      exact (A_inv.contDiff.add contDiff_const).contDiffOn
    exact contDiffOn_const.mul (hu₁.comp haff (fun b' hb' => by rwa [hW_pre] at hb'))
  obtain ⟨e₁, he₁_eq⟩ := he₁
  let φ : (ιV '' W₁ : Set (ℝ × ℝ)) ≃ₜ W₁ :=
    { toFun := fun b' => ⟨ιV_inv b', by obtain ⟨b, hb, heq⟩ := b'.2; rw [← heq, h_inv_left]; exact hb⟩
      invFun := fun b => ⟨ιV b, mem_image_of_mem ιV b.2⟩
      left_inv := fun b' => Subtype.ext (h_inv_right b')
      right_inv := fun b => Subtype.ext (h_inv_left b)
      continuous_toFun := continuous_induced_rng.2 (cιV_inv.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2 (cιV.comp continuous_subtype_val) }
  have hdiff : V '' M₁ \ V '' K₁ = V '' (M₁ \ K₁) := (image_diff V.injective M₁ K₁).symm
  let ψ : (M₁ \ K₁ : Set E3) ≃ₜ (V '' M₁ \ V '' K₁ : Set E3) :=
    { toFun := fun x => ⟨V x, by rw [hdiff]; exact mem_image_of_mem V x.2⟩
      invFun := fun y => ⟨V.symm y, by
        have hy : (y : E3) ∈ V '' (M₁ \ K₁) := by rw [← hdiff]; exact y.2
        obtain ⟨x, hx, hxy⟩ := hy
        rw [← hxy, V.symm_apply_apply]; exact hx⟩
      left_inv := fun x => Subtype.ext (V.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (V.apply_symm_apply y)
      continuous_toFun := continuous_induced_rng.2 (V.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2 (V.symm.continuous.comp continuous_subtype_val) }
  have hV_lin (x y : E3) : V (x + y) = V x + DV y := by
    rw [hDV (x + y), hDV x, map_add]; abel
  have hgrad_at (b' : ℝ × ℝ) (hb' : b' ∈ ιV '' W₁) :
      helicoidGradNorm p' u₁' b' = helicoidGradNorm p u₁ (ιV_inv b') := by
    have hmem : ιV_inv b' ∈ W₁ := by rwa [hW_pre] at hb'
    have hdiffAt : DifferentiableAt ℝ u₁ (ιV_inv b') :=
      (hu₁.differentiableOn one_ne_zero).differentiableAt (hW₁o.mem_nhds hmem)
    have hfd : fderiv ℝ u₁' b' = ε₃ • (fderiv ℝ u₁ (ιV_inv b')).comp A_inv := by
      have hfun : u₁' = fun z => ε₃ * u₁ (A_inv z + (0, -(ε₂ * ϑ₁))) := by
        funext z; dsimp only [u₁']; rw [hιV_inv_aff]
      rw [hfun]
      have hdiffAt' : HasFDerivAt u₁ (fderiv ℝ u₁ (A_inv b' + (0, -(ε₂ * ϑ₁))))
          (A_inv b' + (0, -(ε₂ * ϑ₁))) := by
        rw [← hιV_inv_aff b']; exact hdiffAt.hasFDerivAt
      have hcomp := (hdiffAt'.comp b' (A_inv.hasFDerivAt.add_const (0, -(ε₂ * ϑ₁)))).const_mul ε₃
      rw [← hιV_inv_aff b'] at hcomp
      exact hcomp.fderiv
    unfold helicoidGradNorm
    rw [hfd]
    congr 1
    have e1 : A_inv (1, 0) = ε₁ • ((1 : ℝ), (0 : ℝ)) := by rw [hA_inv]; simp
    have e2 : A_inv (0, 1) = ε₂ • ((0 : ℝ), (1 : ℝ)) := by rw [hA_inv]; simp
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e1, e2, map_smul,
      smul_eq_mul]
    have hd : (ιV_inv b').1 ^ 2 + p ^ 2 = b'.1 ^ 2 + p' ^ 2 := by
      dsimp only [ιV_inv]; rw [hp2]; rcases hε₁ with rfl | rfl <;> ring
    rw [hd]
    have n1 (x : ℝ) : (ε₃ * (ε₁ * x)) ^ 2 = x ^ 2 := by
      rcases hε₃ with rfl | rfl <;> rcases hε₁ with rfl | rfl <;> ring
    have n2 (x : ℝ) : (ε₃ * (ε₂ * x)) ^ 2 = x ^ 2 := by
      rcases hε₃ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> ring
    rw [n1, n2]
  have hgrad_comp (b : ℝ × ℝ) (hb : b ∈ W₁) :
      helicoidGradNorm p' u₁' (ιV b) = helicoidGradNorm p u₁ b := by
    rw [hgrad_at (ιV b) (mem_image_of_mem ιV hb), h_inv_left]
  have habs3 : |ε₃| = 1 := by rcases hε₃ with rfl | rfl <;> norm_num
  refine ⟨hK₁.image V.continuous, image_mono hK₁M, hWo', hWc', hu₁'_smooth,
    ⟨φ.trans (e₁.trans ψ), fun b' => ?_⟩, hgrad_comp, ?_⟩
  · change V (e₁ (φ b') : E3) = _
    rw [he₁_eq]
    change V (helicoidMap p (ιV_inv b') + u₁ (ιV_inv b') • helicoidNormal p (ιV_inv b')) = _
    rw [hV_lin, map_smul, hH, hN]
    have hr := h_inv_right b'
    change (ε₁ * (ιV_inv b').1, ε₂ * (ιV_inv b').2 + ϑ₁) = b' at hr
    rw [hr, smul_smul]
    congr 2; dsimp only [u₁']; ring
  · have hL : Tendsto ιV_inv (cobounded (ℝ × ℝ) ⊓ 𝓟 (ιV '' W₁)) (cobounded (ℝ × ℝ) ⊓ 𝓟 W₁) := by
      refine Tendsto.inf ?_ (tendsto_principal_principal.mpr fun b' hb' => by rwa [hW_pre] at hb')
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hb0 : Tendsto (fun b' : ℝ × ℝ => ‖b'‖ + -|ϑ₁|) (cobounded (ℝ × ℝ)) atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
      refine tendsto_atTop_mono (fun b' => ?_) hb0
      have hε₁_abs : |ε₁| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
      have hε₂_abs : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
      dsimp only [ιV_inv]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, hε₁_abs, hε₂_abs, one_mul]
      have t1 : |b'.2| - |ϑ₁| ≤ |b'.2 - ϑ₁| := abs_sub_abs_le_abs_sub b'.2 ϑ₁
      rcases le_total |b'.1| |b'.2| with hb | hb
      · rw [max_eq_right hb]
        exact (by linarith : |b'.2| + -|ϑ₁| ≤ |b'.2 - ϑ₁|).trans (le_max_right _ _)
      · rw [max_eq_left hb]
        exact (by linarith [abs_nonneg ϑ₁] : |b'.1| + -|ϑ₁| ≤ |b'.1|).trans (le_max_left _ _)
    refine (hdec₁.comp hL).congr' ?_
    filter_upwards [inf_le_right (a := cobounded (ℝ × ℝ)) (mem_principal_self (ιV '' W₁))] with b' hb'
    simp only [Function.comp_apply]
    rw [hgrad_at b' hb']
    change |u₁ (ιV_inv b')| + helicoidGradNorm p u₁ (ιV_inv b') =
      |ε₃ * u₁ (ιV_inv b')| + helicoidGradNorm p u₁ (ιV_inv b')
    simp only [abs_mul, habs3, one_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_claim_3_3_part_1
#print axioms TwoAxisHelicoid.Paper.paper_claim_3_3_part_2
