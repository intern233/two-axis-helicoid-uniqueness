import TwoAxisHelicoid.PaperClaim33
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.PaperTwoLinesExact

/-!
# Sections 1–4 Statement-Level Faithfulness Completions

Closes the statement-level faithfulness gaps found in the line-by-line audit of Sections 1–4
of `reference/main_sysv2.tex`:

* **Lemma 3.2(1) (`lem:graph-end-invariance(1)`)** (`paper_lemma_3_2_part_1`): representation
  independence of `HasC1GraphEnd M H` over every Euclidean isometry `U'` and nonzero pitch `p'`
  with `H = U'(H_{p'})`.
* **Lemma 3.2(2) (`lem:graph-end-invariance(2)`)** (`paper_lemma_3_2_part_2`): similarity
  invariance of `HasC1GraphEnd` and helicoid axes for every similarity `Θ(x) = c • U x`, `c > 0`.
* **Lemma 3.5 (`lem:class-invariance`)** (`paper_lemma_3_5`): similarity invariance of `InClassC`
  together with the explicit second conclusion that `IsClassCData` holds for `(Θ(M), Θ(H), Θ(Z), Θ(ℓ))`.
* **Proposition 3.10(5) (`prop:standard(5)`)** (`paper_proposition_3_10_part_5`): directly from
  `InStandardPosition M p`, proves invariance under all three half-turns `R_Z`, `R_L`, and
  `R_Z ∘ R_L` (about the `x₂`-axis).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Matrix
open scoped RealInnerProductSpace

/-- **Lemma 3.2(1) (`lem:graph-end-invariance(1)`)**: if `M` has a `C¹` graph end over a helicoid
`H`, then `U'⁻¹(M)` has a `C¹` graph end over `H_{p'}` for every Euclidean isometry `U'` and
every `p' ≠ 0` with `H = U'(H_{p'})`. -/
theorem paper_lemma_3_2_part_1 {M H : Set E3} (h : HasC1GraphEnd M H)
    (U' : E3 ≃ᵢ E3) {p' : ℝ} (hp' : p' ≠ 0) (hH : H = U' '' helicoidSurface p') :
    HasC1GraphEndOverStandard (U'.symm '' M) p' := by
  obtain ⟨U, p, hp, hHU, K₁, W₁, u₁, hK₁, hK₁M, hW₁o, hW₁c, hu₁, he₁, hdec₁⟩ := h
  let V : E3 ≃ᵢ E3 := U.trans U'.symm
  have hVH : V '' helicoidSurface p = helicoidSurface p' := by
    have h1 : U '' helicoidSurface p = U' '' helicoidSurface p' := hHU.symm.trans hH
    calc
      V '' helicoidSurface p = U'.symm '' (U '' helicoidSurface p) := by
        rw [image_image]; rfl
      _ = U'.symm '' (U' '' helicoidSurface p') := by rw [h1]
      _ = helicoidSurface p' := by
        rw [image_image]
        simp
  have hVM : V '' (U.symm '' M) = U'.symm '' M := by
    rw [image_image]
    congr 1
    funext x
    change U'.symm (U (U.symm x)) = U'.symm x
    rw [U.apply_symm_apply]
  obtain ⟨DV, ε₁, ε₂, ε₃, ϑ₁, hDV, habs, hε₁, hε₂, hε₃, hmap, hnorm, -⟩ :=
    paper_claim_3_3_part_1 V hp hp' hVH
  obtain ⟨hK', hK'M, hW'o, hW'c, hu', he', -, hdec'⟩ :=
    paper_claim_3_3_part_2 V DV hDV habs hε₁ hε₂ hε₃ hmap hnorm
      hK₁ hK₁M hW₁o hW₁c hu₁ he₁ hdec₁
  rw [hVM] at hK'M he'
  exact ⟨V '' K₁, (fun b => (ε₁ * b.1, ε₂ * b.2 + ϑ₁)) '' W₁,
    fun b' => ε₃ * u₁ (ε₁ * b'.1, ε₂ * (b'.2 - ϑ₁)),
    hK', hK'M, hW'o, hW'c, hu', he', hdec'⟩

/-- **Lemma 3.2(2) (`lem:graph-end-invariance(2)`)**: for any similarity `Θ(x) = c • U(x)` (`c > 0`,
`U` a Euclidean isometry), if `M` has a `C¹` graph end over a helicoid `H` with axis `Z_H`, then
`Θ(M)` has a `C¹` graph end over `Θ(H)`, and the axis of `Θ(H)` is `Θ(Z_H)`. -/
theorem paper_lemma_3_2_part_2 {M H Z : Set E3} {c : ℝ} (hc : 0 < c) (U : E3 ≃ᵢ E3)
    (h : HasC1GraphEnd M H) (hHZ : IsHelicoidWithAxis H Z) :
    let Θ : E3 → E3 := fun x => c • U x
    HasC1GraphEnd (Θ '' M) (Θ '' H) ∧ IsHelicoidWithAxis (Θ '' H) (Θ '' Z) := by
  intro Θ
  have hM : Θ '' M = (fun x => c • x) '' (U '' M) := by rw [image_image]
  have hH : Θ '' H = (fun x => c • x) '' (U '' H) := by rw [image_image]
  have hZ : Θ '' Z = (fun x => c • x) '' (U '' Z) := by rw [image_image]
  rw [hM, hH, hZ]
  exact ⟨graphEnd_smul' hc (graphEnd_isometry U h),
    helicoidAxis_smul hc (helicoidAxis_isometry U hHZ)⟩

/-- **Lemma 3.5 (`lem:class-invariance`)**: the class `𝓒` is invariant under similarities, and
Definition 3.4(3) (`IsClassCData`) holds for `Θ(M)` with `Θ(H)`, `Θ(Z)`, and `Θ(ℓ)`. -/
theorem paper_lemma_3_5 {M H Z ℓ : Set E3} {c : ℝ} (hc : 0 < c) (V : E3 ≃ᵢ E3)
    (hM : InClassC M) (hd : IsClassCData M H Z ℓ) :
    let Θ : E3 → E3 := fun x => c • V x
    InClassC (Θ '' M) ∧ IsClassCData (Θ '' M) (Θ '' H) (Θ '' Z) (Θ '' ℓ) := by
  intro Θ
  refine ⟨classC_similarity hc V hM, ?_⟩
  obtain ⟨w, v, hHZ, hge, hZM, hZw, hℓv, hℓM, horth⟩ := hd
  have hM' : Θ '' M = (fun x => c • x) '' (V '' M) := by rw [image_image]
  have hH' : Θ '' H = (fun x => c • x) '' (V '' H) := by rw [image_image]
  have hZ' : Θ '' Z = (fun x => c • x) '' (V '' Z) := by rw [image_image]
  have hℓ' : Θ '' ℓ = (fun x => c • x) '' (V '' ℓ) := by rw [image_image]
  let A := V.toRealAffineIsometryEquiv.linearIsometryEquiv
  refine ⟨c • A w, c • A v, ?_, ?_, image_mono hZM, ?_, ?_, image_mono hℓM, ?_⟩
  · rw [hH', hZ']
    exact helicoidAxis_smul hc (helicoidAxis_isometry V hHZ)
  · rw [hM', hH']
    exact graphEnd_smul' hc (graphEnd_isometry V hge)
  · rw [hZ']
    exact line_smul hc (line_isometry V hZw)
  · rw [hℓ']
    exact line_smul hc (line_isometry V hℓv)
  · rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, horth]
    simp

/-- **Proposition 3.10(5) (`prop:standard(5)`)**: if `M` is in standard position with some pitch,
then `R_Z(M) = M`, `R_L(M) = M`, and the half-turn `(R_Z ∘ R_L)(x) = (-x₁, x₂, -x₃)` about the
`x₂`-axis maps `M` onto `M`. -/
theorem paper_proposition_3_10_part_5 {M : Set E3} {p : ℝ} (hstd : InStandardPosition M p) :
    let RZ : E3 → E3 := fun x => coordinateToEuclidean ![-WithLp.ofLp x 0, -WithLp.ofLp x 1, WithLp.ofLp x 2]
    let RL : E3 → E3 := fun x => coordinateToEuclidean ![WithLp.ofLp x 0, -WithLp.ofLp x 1, -WithLp.ofLp x 2]
    RZ '' M = M ∧ RL '' M = M ∧
      (∀ x : E3, RZ (RL x) = coordinateToEuclidean ![-WithLp.ofLp x 0, WithLp.ofLp x 1, -WithLp.ofLp x 2]) ∧
      (RZ ∘ RL) '' M = M := by
  intro RZ RL
  obtain ⟨⟨⟨s, rfl⟩, -⟩, -, -, hx3, hx1⟩ := hstd
  have hv_ne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 2; norm_num at this
  have hw_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have horth : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have lv : ∀ r : ℝ, (0 : Fin 3 → ℝ) + r • (![0, 0, 1] : Fin 3 → ℝ) ∈ range s.position := by
    intro r
    have hmem : coordinateToEuclidean ![0, 0, r] ∈ s.image := hx3 ⟨r, rfl⟩
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, ?_⟩
    have hq' : s.position q = ![0, 0, r] := by
      have := congrArg WithLp.ofLp hq
      simpa [coordinateToEuclidean] using this
    rw [hq']
    ext j; fin_cases j <;> simp
  have lw : ∀ r : ℝ, (0 : Fin 3 → ℝ) + r • (![1, 0, 0] : Fin 3 → ℝ) ∈ range s.position := by
    intro r
    have hmem : coordinateToEuclidean ![r, 0, 0] ∈ s.image := hx1 ⟨r, rfl⟩
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, ?_⟩
    have hq' : s.position q = ![r, 0, 0] := by
      have := congrArg WithLp.ofLp hq
      simpa [coordinateToEuclidean] using this
    rw [hq']
    ext j; fin_cases j <;> simp
  obtain ⟨hZ_pos, hX_pos⟩ := s.orthogonal_lines_half_turns 0 0 ![0, 0, 1] ![1, 0, 0]
    hv_ne hw_ne horth lv lw
  have hunitZ : spatialUnitVector (![0, 0, 1] : Fin 3 → ℝ) = ![0, 0, 1] := by
    unfold spatialUnitVector
    have hnorm : Real.sqrt ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1]) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hnorm, inv_one, one_smul]
  have hunitX : spatialUnitVector (![1, 0, 0] : Fin 3 → ℝ) = ![1, 0, 0] := by
    unfold spatialUnitVector
    have hnorm : Real.sqrt ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0]) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hnorm, inv_one, one_smul]
  rw [hunitZ] at hZ_pos
  rw [hunitX] at hX_pos
  have hRZ_eq (y : Fin 3 → ℝ) :
      RZ (coordinateToEuclidean y) = coordinateToEuclidean (horizontalLineHalfTurn 0 ![0, 0, 1] y) := by
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · simp [horizontalLineHalfTurn, dotProduct, Fin.sum_univ_three, coordinateToEuclidean]
    · simp [horizontalLineHalfTurn, dotProduct, Fin.sum_univ_three, coordinateToEuclidean]
    · simp [horizontalLineHalfTurn, dotProduct, Fin.sum_univ_three, coordinateToEuclidean]
      ring
  have hRL_eq (y : Fin 3 → ℝ) :
      RL (coordinateToEuclidean y) = coordinateToEuclidean (horizontalLineHalfTurn 0 ![1, 0, 0] y) := by
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · simp [horizontalLineHalfTurn, dotProduct, Fin.sum_univ_three, coordinateToEuclidean]
      ring
    · simp [horizontalLineHalfTurn, dotProduct, Fin.sum_univ_three, coordinateToEuclidean]
    · simp [horizontalLineHalfTurn, dotProduct, Fin.sum_univ_three, coordinateToEuclidean]
  have hRZ : RZ '' s.image = s.image := by
    rw [PaperSurface.image, Set.range_comp, image_image]
    simp_rw [hRZ_eq]
    rw [← image_image, hZ_pos]
  have hRL : RL '' s.image = s.image := by
    rw [PaperSurface.image, Set.range_comp, image_image]
    simp_rw [hRL_eq]
    rw [← image_image, hX_pos]
  have hcomp (x : E3) :
      RZ (RL x) = coordinateToEuclidean ![-WithLp.ofLp x 0, WithLp.ofLp x 1, -WithLp.ofLp x 2] := by
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp [RL, coordinateToEuclidean]
  have hRZRL : (RZ ∘ RL) '' s.image = s.image := by
    rw [image_comp, hRL, hRZ]
  exact ⟨hRZ, hRL, hcomp, hRZRL⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_3_2_part_1
#print axioms TwoAxisHelicoid.Paper.paper_lemma_3_2_part_2
#print axioms TwoAxisHelicoid.Paper.paper_lemma_3_5
#print axioms TwoAxisHelicoid.Paper.paper_proposition_3_10_part_5
