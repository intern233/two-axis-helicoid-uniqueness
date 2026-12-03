import TwoAxisHelicoid.PaperParabolicLiouville
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane
import TwoAxisHelicoid.PaperDoublePlaneAtIsolatedOrigin
import TwoAxisHelicoid.PaperActualHalfstableClosedHalfspace

/-!
# Unconditional Halfspace Barrier and Origin-Plane Planarity for Double Blowdown Leaves

Using `PaperParabolicLiouville` (which combines `PaperHyperbolicRiemannSurfaceUniformization`
and the Perron/Liouville dichotomy on the universal cover of the oriented double cover),
we eliminate the `ExactOrderedAreaJacobiComparison` parameter from both theorems of
`PaperIsolatedDoubleLeafPlaneBarrier` and establish the unconditional two-axis isolated-origin
double-plane consequence whenever one flat leaf through the origin exists.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper

open Set Filter Function Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- A flat blowdown leaf with at most one singular accumulation point `o ∉ A.leaf x`
fills its entire supporting affine plane minus `{o}` (no global countability hypothesis on `S` needed). -/
theorem BlowdownRegularAtlas.single_accumulation_flat_leaf_eq_plane_sdiff
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x m o : E3} (reg : x ∈ L \ S) (hm : ‖m‖ = 1)
    (orth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0)
    (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o}) :
    A.leaf x = {y : E3 | ⟪y, m⟫_ℝ = ⟪x, m⟫_ℝ} \ {o} := by
  let P : Set E3 := {y : E3 | ⟪y, m⟫_ℝ = ⟪x, m⟫_ℝ} \ {o}
  have hP_conn : IsPreconnected P :=
    (isPathConnected_plane_sdiff_of_countable_slice hm
      ((countable_singleton o).mono inter_subset_left)).isConnected.isPreconnected
  have hsub_P : A.leaf x ⊆ P := fun y hy =>
    ⟨A.leaf_contained_in_plane_of_constant_normal x m orth y hy,
     fun hyo => absent (by rw [Set.mem_singleton_iff.mp hyo] at hy; exact hy)⟩
  obtain ⟨W, hWo, hW⟩ := A.leaf_open_in_plane_of_constant_normal reg hm orth
  have hWP : W ∩ P = A.leaf x := by
    ext y
    constructor
    · rintro ⟨hyW, hypl, _⟩
      exact hW.symm ▸ ⟨hyW, hypl⟩
    · intro hy
      exact ⟨(hW ▸ hy).1, hsub_P hy⟩
  have hclP : closure (A.leaf x) ∩ P = A.leaf x := by
    ext y
    constructor
    · rintro ⟨hyc, hypl, hyne⟩
      have hynS : y ∉ S := fun hyS => hyne (only ⟨hyc, hyS⟩)
      exact raw_single_flat_leaf_closed_away_from_singular hfiner A regular hits outside
        reg hm orth hyc hynS hypl
    · intro hy
      exact ⟨subset_closure hy, hsub_P hy⟩
  have hcover : P ⊆ W ∪ (closure (A.leaf x))ᶜ := by
    intro y hyP
    by_cases hyc : y ∈ closure (A.leaf x)
    · have hyl : y ∈ A.leaf x := hclP ▸ ⟨hyc, hyP⟩
      exact Or.inl (hWP ▸ hyl).1
    · exact Or.inr hyc
  have hdisj : (P ∩ (W ∩ (closure (A.leaf x))ᶜ)) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hyP hyW hyc
    exact hyc (subset_closure (hWP ▸ ⟨hyW, hyP⟩))
  have hxP : x ∈ P := hsub_P (A.mem_leaf_self x)
  have hxW : x ∈ W := (hWP ▸ A.mem_leaf_self x).1
  have hP_sub_W : P ⊆ W := by
    by_contra hnot
    obtain ⟨y, hyP, hyW⟩ := Set.not_subset.mp hnot
    have hyc : y ∈ (closure (A.leaf x))ᶜ := (hcover hyP).resolve_left hyW
    obtain ⟨z, hzP, hzW, hzc⟩ := hP_conn W (closure (A.leaf x))ᶜ hWo isClosed_closure.isOpen_compl
      hcover ⟨x, hxP, hxW⟩ ⟨y, hyP, hyc⟩
    have : z ∈ (∅ : Set E3) := hdisj ▸ ⟨hzP, hzW, hzc⟩
    exact this
  ext y
  constructor
  · exact fun hy => hsub_P hy
  · exact fun hyP => hWP ▸ ⟨hP_sub_W hyP, hyP⟩

/-- Any affine plane minus a single point that is contained in a closed halfspace `{y | 0 ≤ T y}`
must be a level set of `T`. -/
private lemma linear_const_on_punctured_plane_of_nonneg
    {x m o : E3} (hm : ‖m‖ = 1) (T : E3 →L[ℝ] ℝ)
    (hnonneg : ∀ y ∈ ({y : E3 | ⟪y, m⟫_ℝ = ⟪x, m⟫_ℝ} \ {o}), 0 ≤ T y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ ({y : E3 | ⟪y, m⟫_ℝ = ⟪x, m⟫_ℝ} \ {o}), T y = c := by
  have hm_sq : ⟪m, m⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hzero_on_perp : ∀ w : E3, ⟪w, m⟫_ℝ = 0 → T w = 0 := by
    intro w hwm
    by_contra hTw
    let u : E3 := if T w < 0 then w else -w
    have hum : ⟪u, m⟫_ℝ = 0 := by
      dsimp only [u]; split_ifs <;> simp [hwm]
    have hTu : T u < 0 := by
      dsimp only [u]
      split_ifs with hlt
      · exact hlt
      · have hgt : 0 < T w := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hTw)
        simp [hgt]
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hTu; exact lt_irrefl 0 hTu
    -- Pick a large positive t avoiding `x + t • u = o` and making `T (x + t • u) < 0`
    have hneg_pos : 0 < -T u := by linarith
    let t₀ : ℝ := max (|T x| / (-T u) + 1) (‖o - x‖ / ‖u‖ + 1)
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hneg_pos.le) zero_lt_one) (le_max_left _ _)
    have h1 : |T x| / (-T u) < t₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h2 : ‖o - x‖ / ‖u‖ < t₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let y : E3 := x + t₀ • u
    have hy_pl : ⟪y, m⟫_ℝ = ⟪x, m⟫_ℝ := by
      simp [y, inner_add_left, real_inner_smul_left, hum]
    have hy_ne_o : y ≠ o := by
      intro heq
      have hnorm : ‖t₀ • u‖ = ‖o - x‖ := by
        have : t₀ • u = o - x := by rw [← heq]; dsimp only [y]; abel
        rw [this]
      rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le] at hnorm
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hlt : ‖o - x‖ < t₀ * ‖u‖ := (div_lt_iff₀ hu_pos).mp h2
      linarith
    have hy_nn : 0 ≤ T y := hnonneg y ⟨hy_pl, hy_ne_o⟩
    have hTy : T y = T x + t₀ * T u := by simp [y, map_add, map_smul, smul_eq_mul]
    have hlt2 : |T x| < t₀ * (-T u) := (div_lt_iff₀ hneg_pos).mp h1
    have habs : T x ≤ |T x| := le_abs_self (T x)
    linarith
  refine ⟨T x, ?_, fun y hy => ?_⟩
  · by_cases hxo : x = o
    · -- pick any nonzero `w ⊥ m`, then `x + w ∈ plane \ {o}` and `T (x + w) = T x`
      obtain ⟨w, hwm, hwne⟩ : ∃ w : E3, ⟪w, m⟫_ℝ = 0 ∧ w ≠ 0 := by
        have hfin : Module.finrank ℝ (normalReferencePlane m) = 2 := normalReferencePlane_finrank hm
        have hnt : Nontrivial (normalReferencePlane m) :=
          Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; norm_num)
        obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : normalReferencePlane m)
        exact ⟨w, (normalReferencePlane_mem m w).mp hw, fun h0 => hne (Subtype.ext h0)⟩
      have h1 : x + w ∈ ({y : E3 | ⟪y, m⟫_ℝ = ⟪x, m⟫_ℝ} \ {o}) := by
        refine ⟨by simp [inner_add_left, hwm], fun heq => hwne ?_⟩
        have : x + w = x := by rw [Set.mem_singleton_iff.mp heq, ← hxo]
        exact add_left_cancel (this.trans (add_zero x).symm)
      have h2 := hnonneg (x + w) h1
      rw [map_add, hzero_on_perp w hwm, add_zero] at h2
      exact h2
    · exact hnonneg x ⟨rfl, hxo⟩
  · have hwm : ⟪y - x, m⟫_ℝ = 0 := by rw [inner_sub_left, hy.1, sub_self]
    have h0 := hzero_on_perp (y - x) hwm
    rw [map_sub, sub_eq_zero] at h0
    exact h0

/-- **Unconditional halfspace flatness** (zero `ExactOrderedAreaJacobiComparison`):
any double blowdown leaf with at most one singular accumulation point `o ∉ A.leaf x`
that is bounded below in some unit direction `n` is flat. -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_flat_of_halfspace
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    {n : E3} (hn : ‖n‖ = 1) {c₀ : ℝ} (hhalf : ∀ y ∈ A.leaf x, c₀ ≤ ⟪y, n⟫_ℝ) :
    ∃ m : E3, ‖m‖ = 1 ∧ (∃ c : ℝ, ∀ y ∈ A.leaf x, ⟪y, m⟫_ℝ = c) ∧
      (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0) := by
  have hn_dot : n.ofLp ⬝ᵥ n.ofLp = 1 := by
    have h1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h1
  have hhalf_dot : ∀ y ∈ A.leaf x, c₀ ≤ n.ofLp ⬝ᵥ y.ofLp := fun y hy => by
    have h1 := hhalf y hy
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h1
  obtain ⟨m_vec, c, hm_dot, hflat⟩ := A.single_accumulation_double_leaf_planar_of_halfspace
    hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o absent only hn_dot hhalf_dot
  let m : E3 := WithLp.toLp 2 m_vec
  have hm_norm : ‖m‖ = 1 := by
    have hsq : ‖m‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [m, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hm_dot
    nlinarith [norm_nonneg m]
  have hconst : ∀ y ∈ A.leaf x, ⟪y, m⟫_ℝ = c := fun y hy => by
    have h1 := hflat y hy
    simpa only [m, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h1
  have hconst_T : A.leaf x ⊆ {y : E3 | innerSL ℝ m y = c} := fun y hy => by
    change ⟪m, y⟫_ℝ = c
    rw [real_inner_comm]
    exact hconst y hy
  have horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0 := fun y hy v hv =>
    (real_inner_comm _ _).trans (A.leaf_tangent_of_constant_height reg (innerSL ℝ m) hconst_T y hy v hv)
  exact ⟨m, hm_norm, ⟨c, hconst⟩, horth⟩

/-- **Unconditional drop-in upgrade of `PaperIsolatedDoubleLeafPlaneBarrier.isolated_double_leaf_in_closed_halfspace`**
with `ExactOrderedAreaJacobiComparison` completely removed! -/
theorem BlowdownRegularAtlas.isolated_double_leaf_in_closed_halfspace_unconditional
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    (T : E3 →L[ℝ] ℝ) (nonneg : ∀ q : IntrinsicBlowdownLeaf A x, 0 ≤ T q.position) :
    ∃ c : ℝ, 0 ≤ c ∧ A.leaf x ⊆ {y | T y = c} := by
  let v : E3 := (InnerProductSpace.toDual ℝ E3).symm T
  have hTv : ∀ y : E3, T y = ⟪v, y⟫_ℝ := fun y => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E3) (y := T) (x := y)
    exact this.symm
  by_cases hv : v = 0
  · refine ⟨0, le_rfl, fun y _ => ?_⟩
    change T y = 0
    rw [hTv y, hv, inner_zero_left]
  · let n : E3 := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hn : ‖n‖ = 1 := by
      simp [n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hhalf : ∀ y ∈ A.leaf x, (0 : ℝ) ≤ ⟪y, n⟫_ℝ := fun y hy => by
      have h1 : 0 ≤ T y := nonneg ⟨y, hy⟩
      rw [hTv y, real_inner_comm] at h1
      change 0 ≤ ⟪y, ‖v‖⁻¹ • v⟫_ℝ
      rw [real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hv_pos.le) h1
    obtain ⟨m, hm, _, horth⟩ := A.single_accumulation_double_leaf_flat_of_halfspace
      hN_cont hN_unit hN_perp hfiner regular hits outside reg p double absent only hn hhalf
    have hleaf_eq := A.single_accumulation_flat_leaf_eq_plane_sdiff
      hfiner regular hits outside reg hm horth absent only
    obtain ⟨c, hc, hTc⟩ := linear_const_on_punctured_plane_of_nonneg hm T (fun y hy => by
      have hyl : y ∈ A.leaf x := hleaf_eq.symm ▸ hy
      exact nonneg ⟨y, hyl⟩)
    exact ⟨c, hc, fun y hy => hTc y (hleaf_eq ▸ hy)⟩

/-- **Unconditional drop-in upgrade of `PaperIsolatedDoubleLeafPlaneBarrier.isolated_double_leaf_planar_if_origin_plane_exists`**
with `ExactOrderedAreaJacobiComparison` completely removed! -/
theorem BlowdownRegularAtlas.isolated_double_leaf_planar_if_origin_plane_exists_unconditional
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    {q n : E3} (regularQ : q ∈ L \ S) (unit : ‖n‖ = 1) (through : ⟪q, n⟫_ℝ = ⟪o, n⟫_ℝ)
    (slice : (S ∩ {y : E3 | ⟪y, n⟫_ℝ = ⟪q, n⟫_ℝ}).Countable)
    (orth : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫_ℝ = 0) :
    ∃ m : E3, ‖m‖ = 1 ∧ ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0 := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := A.intrinsicLeaf_pathConnected reg
  by_contra nf
  have side (u : E3) (hu : ‖u‖ = 1) : ∃ y ∈ A.leaf x, ⟪y, u⟫_ℝ < ⟪o, u⟫_ℝ := by
    by_contra none
    push Not at none
    obtain ⟨m, hm, _, horth_m⟩ := A.single_accumulation_double_leaf_flat_of_halfspace
      hN_cont hN_unit hN_perp hfiner regular hits outside reg p double absent only hu none
    exact nf ⟨m, hm, horth_m⟩
  obtain ⟨y, hy, neg⟩ := side n unit
  obtain ⟨z, hz, opp⟩ := side (-n) (by simpa using unit)
  have pos : ⟪o, n⟫_ℝ < ⟪z, n⟫_ℝ := by simpa [inner_neg_right] using opp
  let h : IntrinsicBlowdownLeaf A x → ℝ := fun w => ⟪w.position, n⟫_ℝ
  have ch : Continuous h := by
    have : h = fun w : IntrinsicBlowdownLeaf A x => innerSL ℝ n w.position := by
      ext w; simp [h, innerSL_apply_apply, real_inner_comm]
    rw [this]
    exact (innerSL ℝ n).continuous.comp (A.intrinsicLeaf_position_continuous reg)
  obtain ⟨w, hzero⟩ := intermediate_value_univ₂
    (a := (⟨y, hy⟩ : IntrinsicBlowdownLeaf A x)) (b := ⟨z, hz⟩) ch
    (continuous_const (y := ⟪o, n⟫_ℝ)) neg.le pos.le
  have whole := raw_one_flat_leaf_fills_its_plane hfiner A regular hits outside regularQ unit orth slice
  have shared : w.position ∈ A.leaf q := by
    rw [whole]
    refine ⟨?_, (A.leaf_subset_regular reg w.mem_leaf).2⟩
    exact hzero.trans through.symm
  rcases A.leaf_eq_or_disjoint x q with same | disj
  · exact nf ⟨n, unit, fun y hy => orth y (same ▸ hy)⟩
  · exact Set.disjoint_left.mp disj w.mem_leaf shared

/-- **Unconditional isolated-origin two-axis double plane** (zero `ExactOrderedAreaJacobiComparison`,
zero a priori flatness hypothesis): in an isolated-origin two-axis blowdown `S ⊆ {0}` with `0 ∈ S`,
the existence of ANY ONE flat leaf through `0` unconditionally forces EVERY double leaf to be
flat and parallel to that plane, and forces the entire punctured plane through `0` to consist
of real moving-normal double points! -/
theorem isolated_origin_one_origin_plane_forces_full_double_plane_unconditional
    (s : PaperSurface) (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    (shrinks : Tendsto a atTop (𝓝 0)) {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (origin : (0 : E3) ∈ S) (iso : S ⊆ {0})
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V →
        surfaceCurvatureScale (fun q => a j • s.position q) p ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ j in atTop, ∃ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∉ V)
    (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (orth : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫_ℝ = 0)
    {q n₀ : E3} (regularQ : q ∈ L \ S) (hn₀ : ‖n₀‖ = 1) (through : ⟪q, n₀⟫_ℝ = 0)
    (orthQ : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫_ℝ = 0) :
    ∃ n : E3, ‖n‖ = 1 ∧
      (∀ y, HasDoubleNormalSheets s N a l S L y → A.leaf y = {z : E3 | ⟪z, n⟫_ℝ = ⟪y, n⟫_ℝ} \ S) ∧
      ∀ y : E3, ⟪y, n⟫_ℝ = 0 → y ∉ S → HasDoubleNormalSheets s N a l S L y := by
  have hflat : ∀ x, HasDoubleNormalSheets s N a l S L x →
      ∃ m : E3, ‖m‖ = 1 ∧ ∀ z ∈ A.leaf x, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, m⟫_ℝ = 0 := by
    intro x hx
    have hreg : x ∈ L \ S := hx.1
    have habsent : (0 : E3) ∉ A.leaf x := fun h0 => (A.leaf_subset_regular hreg h0).2 origin
    have honly : closure (A.leaf x) ∩ S ⊆ {0} := inter_subset_right.trans iso
    have hslice : (S ∩ {y : E3 | ⟪y, n₀⟫_ℝ = ⟪q, n₀⟫_ℝ}).Countable :=
      ((countable_singleton (0 : E3)).mono iso).mono inter_subset_left
    exact A.isolated_double_leaf_planar_if_origin_plane_exists_unconditional
      nc unit orth finer regular hits outside hreg ⟨x, A.mem_leaf_self x⟩ hx
      habsent honly regularQ hn₀ (by simpa using through) hslice orthQ
  exact isolated_origin_flat_double_leaves_force_full_double_plane_through_zero
    s horizontal vertical finer shrinks A iso regular hits outside N nc unit orth hflat

end TwoAxisHelicoid.Paper
