import TwoAxisHelicoid.FirstHitSheets

/-!
# CM II Lemma 2.15: the region above a point of `V_B` misses the surface

`V_B` is the set of points whose normal segment `(Y p, Y p + ρ ν)` misses the surface, where
`ν = ε N p` (`ε = ±1`) is the normal of the chosen orientation.

`upper_region_empty`: for `p ∈ V_B`, no point `q` of the surface has horizontal offset
`< η` over the tangent plane of `p` and height `⟪Y q - Y p, ν⟫ ∈ (4η, ρ - 2η)`.

Take the curvature-scale sheet of `q`. By the "same sheet or disjoint sheets" dichotomy there
are two cases.
* The sheet of `q` is the sheet of `p`. The travel bound `|Y q - Y p| ≤ 4|a|` (with `|a| < η`
  the horizontal offset) contradicts the height `> 4η`.
* The sheets are disjoint. The tilt bound (2.12) makes the sheet of `q` nearly parallel to the
  tangent plane of `p`, so it is a graph over that plane through `q` with Lipschitz constant 2
  (`uniformTangentGraph_graph_over_plane`, based at `x = Y q`). Its point over `Y p` lies on the
  normal line of `p` within `2η` of `q`, i.e. at height in `(0, ρ)`. This contradicts `p ∈ V_B`.

The sheets are only needed at points within `ρ` of `Y p`, so the lemma applies to a disk in a
ball.

`upper_ball_empty`: the upper ball `B_η(Y p + h₀ ν)` (with `5η ≤ h₀`, `h₀ + 3η ≤ ρ`) misses the
surface.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

/-- The orthogonal projection onto the plane normal to a unit vector. -/
theorem upperRegion_projection_eq {n : SurfaceEuclideanSpace} (unit : ‖n‖ = 1)
    (u : SurfaceEuclideanSpace) :
    ((normalReferencePlane n).orthogonalProjectionOnto u : SurfaceEuclideanSpace) =
      u - ⟪u, n⟫ • n := by
  rw [normalReferencePlane_projection unit]
  simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply, real_inner_comm u n]

/-- **The region above a point of `V_B` misses the surface.** -/
theorem upper_region_empty {p₁ : M} {B R₁ r r' τ ρ η ε : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B R₁)
    (sheet : ∀ q : M, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁)‖ ≤ ρ →
      UniformTangentGraph Y N q B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B) (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    (free : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p₁) + s • (ε • N p₁))
    (hrR : r ≤ R₁) (fits : 4 * r + ρ < R₁) (rpos : 0 < r)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (tiltSmall : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ (1 / 4) ^ 2)
    (small : 4 * B * r ≤ 1 / 4) (hr' : η < r') (room' : 2 * r' < r / 2) (q : M)
    (horizontal : ‖(normalReferencePlane (N p₁)).orthogonalProjectionOnto
      (coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁))‖ < η)
    (height : ⟪coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁), ε • N p₁⟫ ∈
      Ioo (4 * η) (ρ - 2 * η)) : False := by
  have unit₁ := unit p₁
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  set ν := ε • N p₁ with hν
  have unitν : ‖ν‖ = 1 := by rw [hν, norm_smul, Real.norm_eq_abs, hεabs, unit₁, one_mul]
  let K₁ := normalReferencePlane (N p₁)
  let P₁ := K₁.orthogonalProjectionOnto
  obtain ⟨v, hv⟩ : ∃ v, v = coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁) :=
    ⟨_, rfl⟩
  rw [← hv] at horizontal height
  have innerν : ∀ u, ⟪u, ν⟫ = ε * ⟪u, N p₁⟫ := fun u => by rw [hν, real_inner_smul_right]
  have heightAbs : |⟪v, N p₁⟫| = |⟪v, ν⟫| := by rw [innerν, abs_mul, hεabs, one_mul]
  obtain ⟨h1, h2⟩ := height
  have vNorm : ‖v‖ < ρ := by
    have dec : v = (P₁ v : SurfaceEuclideanSpace) + ⟪v, N p₁⟫ • N p₁ := by
      rw [upperRegion_projection_eq unit₁]; abel
    calc ‖v‖ = ‖(P₁ v : SurfaceEuclideanSpace) + ⟪v, N p₁⟫ • N p₁‖ := by rw [← dec]
      _ ≤ ‖(P₁ v : SurfaceEuclideanSpace)‖ + ‖⟪v, N p₁⟫ • N p₁‖ := norm_add_le _ _
      _ = ‖P₁ v‖ + |⟪v, ν⟫| := by
          rw [norm_smul, unit₁, mul_one, Real.norm_eq_abs, heightAbs, Submodule.norm_coe]
      _ < η + (ρ - 2 * η) := by
          rw [abs_of_pos (by linarith)]
          exact add_lt_add horizontal h2
      _ ≤ ρ := by linarith
  have close : ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁)‖ ≤ ρ := by
    rw [← hv]; exact vNorm.le
  let Gq := sheet q close
  rcases uniformTangentGraph_same_sheet_or_disjoint G₁ Gq embedded regular unit₁ rpos
    close fits with disjoint | same
  · -- disjoint sheets: the sheet of `q` is a graph over the tangent plane of `p₁`
    let G₁r := G₁.restrict hrR
    have tilt := uniformTangentGraph_sheet_tilt G₁r Gq embedded embedded regular regular
      perpendicular perpendicular unit₁ (unit q) Bp
      (fun a ha b hb h => disjoint a (ball_subset_ball hrR ha) b hb (embedded.injective h))
      hτ hρτ hBτ room close
    obtain ⟨σ, hσ, hsq⟩ := unit_normal_sign_near unit₁ (unit q)
    have hdiv : ‖N p₁ - ⟪N p₁, N q⟫ • N q‖ ≤ (ρ + 10 * (8 * B) * τ ^ 2) / τ := by
      rw [le_div_iff₀ hτ, mul_comm]
      exact tilt
    have near : ‖N p₁ - σ • N q‖ ≤ 1 / 4 := by
      have h0 : 0 ≤ ‖N p₁ - ⟪N p₁, N q⟫ • N q‖ := norm_nonneg _
      have h2' := pow_le_pow_left₀ h0 hdiv 2
      have h3 : ‖N p₁ - σ • N q‖ ^ 2 ≤ (1 / 4) ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp h3
    have r'pos : 0 < r' := lt_trans hη hr'
    obtain ⟨f, hf⟩ := uniformTangentGraph_graph_over_plane Gq (unit q) embedded regular
      perpendicular Bp unit₁ hσ near small r'pos room' (x := coordinateToEuclidean (Y q))
      (ρ := 0) (by rw [sub_self, norm_zero])
    -- the point of the sheet of `q` over `Y p₁`
    obtain ⟨zt, hzt⟩ : ∃ z : ℂ, z = (normalReferencePlaneCoordinates unit₁).symm
        (P₁ (coordinateToEuclidean (Y p₁) - coordinateToEuclidean (Y q))) := ⟨_, rfl⟩
    have ztNorm : ‖zt‖ < η := by
      rw [hzt, LinearIsometryEquiv.norm_map]
      have : P₁ (coordinateToEuclidean (Y p₁) - coordinateToEuclidean (Y q)) = -P₁ v := by
        rw [hv, ← map_neg, neg_sub]
      rw [this, norm_neg]
      exact horizontal
    have ztBall : zt ∈ ball (0 : ℂ) (r' - 0) := by
      rw [sub_zero, mem_ball_zero_iff]
      linarith
    obtain ⟨_, _, hproj0, _, hlip⟩ := hf zt ztBall
    have hproj : P₁ (coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y q)) =
        P₁ (coordinateToEuclidean (Y p₁) - coordinateToEuclidean (Y q)) :=
      calc P₁ (coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y q))
          = normalReferencePlaneCoordinates unit₁ zt := hproj0
        _ = P₁ (coordinateToEuclidean (Y p₁) - coordinateToEuclidean (Y q)) := by
          rw [hzt, LinearIsometryEquiv.apply_symm_apply]
    -- `Y (f zt)` is on the normal line of `p₁`
    have hzero : P₁ (coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y p₁)) = 0 := by
      have e : coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y p₁) =
          (coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y q)) -
            (coordinateToEuclidean (Y p₁) - coordinateToEuclidean (Y q)) := by abel
      rw [e, map_sub, hproj, sub_self]
    have decomp := referencePlane_decomposition unit₁ (z := 0)
      (by rw [map_zero]; exact hzero)
    rw [map_zero, Submodule.coe_zero, add_zero] at decomp
    obtain ⟨s, hs⟩ : ∃ s : ℝ,
        s = ⟪coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y p₁), ν⟫ := ⟨_, rfl⟩
    have decomp' : coordinateToEuclidean (Y (f zt)) = coordinateToEuclidean (Y p₁) + s • ν := by
      have e : s • ν = ⟪coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y p₁), N p₁⟫ •
          N p₁ := by
        rw [hs, innerν, hν, smul_smul]
        congr 1
        linear_combination
          (⟪coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y p₁), N p₁⟫) * hε2
      rw [e]
      exact decomp
    -- the height `s` is within `2η` of the height of `q`
    have lip : ‖coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y q)‖ < 2 * η := by
      calc _ ≤ 2 * (‖zt‖ + 0) := hlip
        _ < 2 * η := by linarith
    have hsdiff : |s - ⟪v, ν⟫| < 2 * η := by
      have e : s - ⟪v, ν⟫ =
          ⟪coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y q), ν⟫ := by
        rw [hs, hv, ← inner_sub_left]
        congr 1
        abel
      rw [e]
      calc _ ≤ ‖coordinateToEuclidean (Y (f zt)) - coordinateToEuclidean (Y q)‖ * ‖ν‖ :=
            abs_real_inner_le_norm _ _
        _ < 2 * η := by rw [unitν, mul_one]; exact lip
    rw [abs_lt] at hsdiff
    exact free s ⟨by linarith, by linarith⟩ (f zt) decomp'
  · -- the same sheet: the travel bound is violated
    obtain ⟨a, ha, hap⟩ := same
    have hproj := G₁.projection a ha
    rw [hap, ← hv] at hproj
    have travel := G₁.travel a ha
    rw [hap, dist_eq_norm, ← hv] at travel
    have ha' : ‖a‖ < η := by rw [← hproj]; exact horizontal
    have hvN : ⟪v, ν⟫ ≤ ‖v‖ := by
      calc ⟪v, ν⟫ ≤ |⟪v, ν⟫| := le_abs_self _
        _ ≤ ‖v‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ = ‖v‖ := by rw [unitν, mul_one]
    linarith

/-- **The upper ball over a point of `V_B` misses the surface.** -/
theorem upper_ball_empty {p₁ : M} {B R₁ r r' τ ρ η ε h₀ : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B R₁)
    (sheet : ∀ q : M, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁)‖ ≤ ρ →
      UniformTangentGraph Y N q B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B) (hε : ε = 1 ∨ ε = -1) (hη : 0 < η)
    (free : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p₁) + s • (ε • N p₁))
    (hrR : r ≤ R₁) (fits : 4 * r + ρ < R₁) (rpos : 0 < r)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (tiltSmall : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ (1 / 4) ^ 2)
    (small : 4 * B * r ≤ 1 / 4) (hr' : η < r') (room' : 2 * r' < r / 2)
    (low : 5 * η ≤ h₀) (high : h₀ + 3 * η ≤ ρ) (q : M) :
    coordinateToEuclidean (Y q) ∉
      ball (coordinateToEuclidean (Y p₁) + h₀ • (ε • N p₁)) η := by
  intro hq
  have unit₁ := unit p₁
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have unitν : ‖ε • N p₁‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hεabs, unit₁, one_mul]
  obtain ⟨v, hv⟩ : ∃ v, v = coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p₁) :=
    ⟨_, rfl⟩
  have hqc : ‖v - h₀ • (ε • N p₁)‖ < η := by
    rw [hv, sub_sub, ← dist_eq_norm]
    exact mem_ball.mp hq
  have Pν : (normalReferencePlane (N p₁)).orthogonalProjectionOnto (ε • N p₁) = 0 := by
    apply Subtype.ext
    rw [upperRegion_projection_eq unit₁, real_inner_smul_left, real_inner_self_eq_norm_sq, unit₁]
    simp
  refine upper_region_empty G₁ sheet embedded regular perpendicular unit Bp hε hη free hrR fits
    rpos hτ hρτ hBτ room tiltSmall small hr' room' q ?_ ?_
  · rw [← hv]
    have e : (normalReferencePlane (N p₁)).orthogonalProjectionOnto v =
        (normalReferencePlane (N p₁)).orthogonalProjectionOnto (v - h₀ • (ε • N p₁)) := by
      rw [map_sub, map_smul, Pν, smul_zero, sub_zero]
    rw [e]
    exact lt_of_le_of_lt
      ((normalReferencePlane (N p₁)).norm_orthogonalProjectionOnto_apply_le _) hqc
  · rw [← hv]
    have e : ⟪v, ε • N p₁⟫ - h₀ = ⟪v - h₀ • (ε • N p₁), ε • N p₁⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unitν]
      ring
    have hb : |⟪v, ε • N p₁⟫ - h₀| < η := by
      rw [e]
      calc _ ≤ ‖v - h₀ • (ε • N p₁)‖ * ‖ε • N p₁‖ := abs_real_inner_le_norm _ _
        _ < η := by rw [unitν, mul_one]; exact hqc
    rw [abs_lt] at hb
    exact ⟨by linarith, by linarith⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.upper_region_empty
#print axioms TwoAxisHelicoid.upper_ball_empty
