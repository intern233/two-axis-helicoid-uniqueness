import TwoAxisHelicoid.PaperGeometricDoubleLeafCurvatureConsequences
import TwoAxisHelicoid.PaperLeafPlanarCurvatureGerm

/-!
# Track A2-9i-2a: Disjoint-Closure Double Leaf Flatness (Low-RSS Split)

Pure AUX-cone module (ZERO `TwoAxisSlabFoliationOfFlatPlane` imports, low RSS) proving:
- **`double_leaf_flat_of_closure_disjoint_S`**: any genuinely double-sheeted regular blowdown
  leaf `A.leaf x` whose closure is disjoint from `S` (`closure (A.leaf x) ∩ S = ∅`) lies in a
  single affine plane `{y : E3 | ⟪y, n⟫ = d}` (`‖n‖ = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private lemma coord_ofLp_9i2a (v : Fin 3 → ℝ) (j : Fin 3) :
    (coordinateToEuclidean v).ofLp j = v j := rfl

/-- Any genuinely double-sheeted regular blowdown leaf whose closure is disjoint from the singular
set `S` is contained in a single affine plane. -/
theorem double_leaf_flat_of_closure_disjoint_S
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (hx : x ∈ L \ S) (hx_double : HasDoubleNormalSheets s N a l S L x)
    (hdisj : closure (A.leaf x) ∩ S = ∅) :
    ∃ (n : E3) (d : ℝ), ‖n‖ = 1 ∧ A.leaf x ⊆ {y : E3 | ⟪y, n⟫ = d} := by
  let _ := A.intrinsicLeafTopology hx
  let _ := A.intrinsicLeafChartedSpace hx
  let _ := A.intrinsicLeaf_isManifold hx
  let _ := A.intrinsicLeaf_hausdorff hx
  let _ := A.intrinsicLeaf_pathConnected hx
  let p₀ : IntrinsicBlowdownLeaf A x := ⟨x, A.mem_leaf_self x⟩
  have hcurv_zero : ∀ q : IntrinsicBlowdownLeaf A x,
      surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x := x)) q = 0 := by
    intro q
    by_contra hne
    have hpos : 0 < surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x := x)) q :=
      lt_of_le_of_ne (surfaceCurvatureScale_nonnegative _ q) (Ne.symm hne)
    let C : ℝ := universalStableCurvatureConstant
    let R : ℝ := (12 * |C| + 1) / surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x := x)) q
    have hR_pos : 0 < R := div_pos (by positivity) hpos
    have hlt : 12 * C < R * surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x := x)) q := by
      have hmul : R * surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x := x)) q = 12 * |C| + 1 :=
        div_mul_cancel₀ _ hpos.ne'
      rw [hmul]
      linarith [le_abs_self C]
    obtain ⟨z, hzS, u, _, _, hu_lim, _⟩ :=
      A.physical_double_has_finite_intrinsic_singular_end hN_cont hN_unit hN_perp hfiner
        regular hits outside hx p₀ hx_double q R hR_pos hlt
    have hz_cl : z ∈ closure (A.leaf x) :=
      mem_closure_of_tendsto hu_lim (Eventually.of_forall fun n => (u n).mem_leaf)
    have : z ∈ (∅ : Set E3) := hdisj ▸ ⟨hz_cl, hzS⟩
    exact this
  obtain ⟨n_raw, d, hn_dot, hplane⟩ :=
    A.flat_curvature_germ_yields_global_affine_plane hx p₀ (Eventually.of_forall hcurv_zero)
  let n : E3 := coordinateToEuclidean n_raw
  have hn_norm : ‖n‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simpa [n, coord_ofLp_9i2a] using hn_dot
  refine ⟨n, d, hn_norm, fun y hy => ?_⟩
  change ⟪y, n⟫ = d
  rw [real_inner_comm, inner_eq_dot]
  exact hplane y hy

end TwoAxisHelicoid.Paper
