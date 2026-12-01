import TwoAxisHelicoid.OtherHalfLemmaA
import TwoAxisHelicoid.TubeLiftContinuation

/-!
# Node D4: CM IV Proposition II.1.3(a) (global graphicality & finite ordered sheets in `E₁ ∩ Σ`)

Formalizes Proposition II.1.3(a) of Colding–Minicozzi IV (`cm3-case-i-and-ii13b.md` §1.1, §1.3 (S3)),
parameterized cleanly over CM I Theorem III.2.4 local horizontal graphicality
(`OtherHalfLocalHorizGraph`):

* `OtherHalfLocalHorizGraph`: uniform local horizontal graphicality on compact radial subintervals
  of `E₁ ∩ Σ`, together with `OtherHalfLocalHorizGraph.of_proportional` (the exact `r_loc = c * ρ`
  form supplied by CM I Theorem III.2.4).
* `otherHalf_propII13a_component_graph`: lifts local horizontal graphs to polar sections avoiding
  `Σ₁` via `lift_eqOn_of_isPreconnected` (`TubeLiftContinuation`), exhausts the open strip
  `otherHalfBandStrip` by compact convex rectangles via `convex_exhaustion_lift`, and proves every
  connected component of `E₁ ∩ Y '' V` is a single continuous graph over `(r_in, r_out) × (φ_a, φ_b)`.
* `otherHalf_propII13a`: proves compactness + local injectivity on the reference vertical segment
  forces **finitely many** components (`m : ℕ`), sorted via `Finset.orderIsoOfFin` +
  `otherHalf_ordered_disjoint_graphs` into `OtherHalfOrderedSheets r_in r_out φ_a φ_b u g`
  whose union equals `E₁ ∩ Y '' V`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric
open scoped Topology

/-! ### 1. Local horizontal graphicality input (CM I Thm III.2.4 interface) -/

/-- Local horizontal graphicality on `E₁ ∩ Y '' V` (the exact local output of CM I Theorem III.2.4
on `E₁ ∩ Σ`): on every compact radial subinterval `[a, b] ⊂ (r_in, r_out)`, there is a uniform
radius `r_loc > 0` such that every point `q ∈ V` with `Y q ∈ E₁` and horizontal radius `∈ [a, b]`
lies on a continuous local horizontal graph `σ` inside `V` over `ball (π q) r_loc` where the
horizontal projection `spatialGraphProjection 0 1 ∘ Y` is locally injective. -/
structure OtherHalfLocalHorizGraph
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (Y : M → Fin 3 → ℝ) (V : Set M)
    (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  localGraph : ∀ a b : ℝ, r_in < a → b < r_out →
    ∃ r_loc : ℝ, 0 < r_loc ∧
      ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
        ‖spatialGraphProjection 0 1 (Y q)‖ ∈ Icc a b →
        ∃ σ : ℂ → M,
          σ (spatialGraphProjection 0 1 (Y q)) = q ∧
          ContinuousOn σ (ball (spatialGraphProjection 0 1 (Y q)) r_loc) ∧
          (∀ w ∈ ball (spatialGraphProjection 0 1 (Y q)) r_loc,
            σ w ∈ V ∧
            spatialGraphProjection 0 1 (Y (σ w)) = w ∧
            LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w))

/-- Convenience constructor from scale-proportional local horizontal graphs (`r_loc = c * ‖π q‖`,
the exact scale-invariant form of CM I Theorem III.2.4). -/
theorem OtherHalfLocalHorizGraph.of_proportional
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hr_in : 0 < r_in)
    {c : ℝ} (hc : 0 < c)
    (hprop : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
      ∃ σ : ℂ → M,
        σ (spatialGraphProjection 0 1 (Y q)) = q ∧
        ContinuousOn σ (ball (spatialGraphProjection 0 1 (Y q))
          (c * ‖spatialGraphProjection 0 1 (Y q)‖)) ∧
        (∀ w ∈ ball (spatialGraphProjection 0 1 (Y q))
            (c * ‖spatialGraphProjection 0 1 (Y q)‖),
          σ w ∈ V ∧
          spatialGraphProjection 0 1 (Y (σ w)) = w ∧
          LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w))) :
    OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u := by
  refine ⟨fun a b ha _ => ⟨c * a, mul_pos hc (hr_in.trans ha), fun q hqV hqE hrad => ?_⟩⟩
  obtain ⟨σ, hσ0, hσc, hσw⟩ := hprop q hqV hqE
  have hsub : ball (spatialGraphProjection 0 1 (Y q)) (c * a) ⊆
      ball (spatialGraphProjection 0 1 (Y q)) (c * ‖spatialGraphProjection 0 1 (Y q)‖) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left hrad.1 hc.le)
  exact ⟨σ, hσ0, hσc.mono hsub, fun w hw => hσw w (hsub hw)⟩

/-! ### 2. Polar distance bound & local polar sections inside `E₁` -/

private lemma otherHalf_polar_map_dist_le {B : ℝ} (x y : ℝ × ℝ)
    (hx0 : 0 ≤ x.1) (hxB : x.1 ≤ B) :
    ‖(y.1 : ℂ) * Complex.exp ((y.2 : ℂ) * I) - (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)‖ ≤
      2 * (1 + B) * dist y x := by
  set z₁ : ℂ := (y.1 : ℂ) * Complex.exp ((y.2 : ℂ) * I)
  set z₀ : ℂ := (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)
  have hre : |z₁.re - z₀.re| ≤ (1 + B) * dist y x := by
    have h1 : z₁.re - z₀.re =
        (y.1 - x.1) * Real.cos y.2 + x.1 * (Real.cos y.2 - Real.cos x.2) := by
      simp only [z₁, z₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      ring
    rw [h1]
    have ht1 : |(y.1 - x.1) * Real.cos y.2| ≤ |y.1 - x.1| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by linarith)
    have ht2 : |x.1 * (Real.cos y.2 - Real.cos x.2)| ≤ B * |y.2 - x.2| := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le y.2 x.2) hx0).trans
        (mul_le_mul_of_nonneg_right hxB (abs_nonneg _))
    have hd1 : |y.1 - x.1| ≤ dist y x := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : |y.2 - x.2| ≤ dist y x := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hB0 : 0 ≤ B := hx0.trans hxB
    calc |(y.1 - x.1) * Real.cos y.2 + x.1 * (Real.cos y.2 - Real.cos x.2)|
        ≤ |(y.1 - x.1) * Real.cos y.2| + |x.1 * (Real.cos y.2 - Real.cos x.2)| := abs_add_le _ _
      _ ≤ |y.1 - x.1| + B * |y.2 - x.2| := add_le_add ht1 ht2
      _ ≤ dist y x + B * dist y x := add_le_add hd1 (mul_le_mul_of_nonneg_left hd2 hB0)
      _ = (1 + B) * dist y x := by ring
  have him : |z₁.im - z₀.im| ≤ (1 + B) * dist y x := by
    have h1 : z₁.im - z₀.im =
        (y.1 - x.1) * Real.sin y.2 + x.1 * (Real.sin y.2 - Real.sin x.2) := by
      simp only [z₁, z₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      ring
    rw [h1]
    have ht1 : |(y.1 - x.1) * Real.sin y.2| ≤ |y.1 - x.1| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by linarith)
    have ht2 : |x.1 * (Real.sin y.2 - Real.sin x.2)| ≤ B * |y.2 - x.2| := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le y.2 x.2) hx0).trans
        (mul_le_mul_of_nonneg_right hxB (abs_nonneg _))
    have hd1 : |y.1 - x.1| ≤ dist y x := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : |y.2 - x.2| ≤ dist y x := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hB0 : 0 ≤ B := hx0.trans hxB
    calc |(y.1 - x.1) * Real.sin y.2 + x.1 * (Real.sin y.2 - Real.sin x.2)|
        ≤ |(y.1 - x.1) * Real.sin y.2| + |x.1 * (Real.sin y.2 - Real.sin x.2)| := abs_add_le _ _
      _ ≤ |y.1 - x.1| + B * |y.2 - x.2| := add_le_add ht1 ht2
      _ ≤ dist y x + B * dist y x := add_le_add hd1 (mul_le_mul_of_nonneg_left hd2 hB0)
      _ = (1 + B) * dist y x := by ring
  have hnorm : ‖z₁ - z₀‖ ≤ |(z₁ - z₀).re| + |(z₁ - z₀).im| := Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.sub_re, Complex.sub_im] at hnorm
  linarith

/-- Polar projection on the subtype `{q : M // q ∈ V ∧ Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u}`. -/
def otherHalfBandPolarProj
    {M : Type*} {Y : M → Fin 3 → ℝ} {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (q : {m : M // m ∈ V ∧ Y m ∈ otherHalfBandSpace r_in r_out φ_a φ_b u}) : ℝ × ℝ :=
  let p := (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).1
  (p.1, p.2.1)

private lemma otherHalfBandPolarProj_continuous
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} (hY : Continuous Y) {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u) :
    Continuous (otherHalfBandPolarProj (Y := Y) (V := V) hB) := by
  have hmap : Continuous (fun q : {m : M // m ∈ V ∧ Y m ∈ otherHalfBandSpace r_in r_out φ_a φ_b u} =>
      (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).1) :=
    continuous_subtype_val.comp (hB.homeomorph.symm.continuous.comp
      ((hY.comp continuous_subtype_val).subtype_mk _))
  exact (continuous_fst.comp hmap).prodMk (continuous_fst.comp (continuous_snd.comp hmap))

private lemma otherHalfBandPolarProj_eq
    {M : Type*} {Y : M → Fin 3 → ℝ} {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (q : {m : M // m ∈ V ∧ Y m ∈ otherHalfBandSpace r_in r_out φ_a φ_b u})
    {p : ℝ × ℝ × ℝ} (hp : p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hEq : Y q.1 = otherHalfBandMap p) :
    otherHalfBandPolarProj hB q = (p.1, p.2.1) := by
  unfold otherHalfBandPolarProj
  have h1 : (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).1 = p := by
    have h2 : otherHalfBandMap (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).1 = otherHalfBandMap p := by
      have ha : (hB.homeomorph (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩)).1 = Y q.1 :=
        congrArg Subtype.val (hB.homeomorph.apply_symm_apply ⟨Y q.1, q.2.2⟩)
      exact ha.trans hEq
    exact hB.map_injOn (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).2 hp h2
  rw [h1]

private lemma otherHalfBandPolarProj_spatial
    {M : Type*} {Y : M → Fin 3 → ℝ} {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (q : {m : M // m ∈ V ∧ Y m ∈ otherHalfBandSpace r_in r_out φ_a φ_b u}) :
    let x := otherHalfBandPolarProj hB q
    Y q.1 = otherHalfBandMap (x.1, x.2, Y q.1 2) ∧
    (x.1, x.2, Y q.1 2) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u ∧
    spatialGraphProjection 0 1 (Y q.1) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
  let p := (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).1
  have hp : p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
    (hB.homeomorph.symm ⟨Y q.1, q.2.2⟩).2
  have hYq : Y q.1 = otherHalfBandMap p :=
    (congrArg Subtype.val (hB.homeomorph.apply_symm_apply ⟨Y q.1, q.2.2⟩)).symm
  have hht : Y q.1 2 = p.2.2 := by rw [hYq]; rfl
  have hpeq : (p.1, p.2.1, Y q.1 2) = p := by
    rw [hht]
  refine ⟨?_, ?_, ?_⟩
  · change Y q.1 = otherHalfBandMap (p.1, p.2.1, Y q.1 2); rw [hpeq]; exact hYq
  · change (p.1, p.2.1, Y q.1 2) ∈ _; rw [hpeq]; exact hp
  · change spatialGraphProjection 0 1 (Y q.1) = (p.1 : ℂ) * Complex.exp ((p.2.1 : ℂ) * I)
    rw [hYq, spatialGraphProjection_otherHalfBandMap]

private lemma otherHalf_propII13a_polar_section
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hEmb : IsClosedEmbedding Y) {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hU_on_V : ∀ x ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      ∃ m ∈ V, Y m = otherHalfBandMap (x.1, x.2, u x) ∧
        LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) m)
    (hLoc : OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u)
    {a b c d : ℝ} (ha : r_in < a) (hab : a ≤ b) (hb : b < r_out)
    (hc : φ_a < c) (hcd : c ≤ d) (hd : d < φ_b) :
    let N := {m : M // m ∈ V ∧ Y m ∈ otherHalfBandSpace r_in r_out φ_a φ_b u}
    ∃ r_pol : ℝ, 0 < r_pol ∧
      ∃ σ : N → (ℝ × ℝ) → N,
        ∀ q : N, otherHalfBandPolarProj hB q ∈ Icc a b ×ˢ Icc c d →
          σ q (otherHalfBandPolarProj hB q) = q ∧
          ContinuousOn (σ q) (ball (otherHalfBandPolarProj hB q) r_pol) ∧
          ∀ w ∈ ball (otherHalfBandPolarProj hB q) r_pol,
            otherHalfBandPolarProj hB (σ q w) = w ∧
            LocallyInjectiveAt (otherHalfBandPolarProj hB) (σ q w) := by
  intro N
  let a' : ℝ := (r_in + a) / 2
  let b' : ℝ := (b + r_out) / 2
  obtain ⟨r_loc, hr_loc_pos, hGraph⟩ := hLoc.localGraph a' b' (by dsimp [a']; linarith) (by dsimp [b']; linarith)
  let margin : ℝ := min ((a - r_in) / 2) (min ((r_out - b) / 2) (min ((c - φ_a) / 2) ((φ_b - d) / 2)))
  have hmargin_pos : 0 < margin := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hb'_pos : 0 < b' := by dsimp [b']; linarith [hB.r_in_pos, ha, hab]
  let r_pol : ℝ := min (margin / 2) (r_loc / (4 * (1 + b')))
  have hr_pol_pos : 0 < r_pol := lt_min (half_pos hmargin_pos) (div_pos hr_loc_pos (by positivity))
  -- Continuous realization `m_u` of `Σ₁` on `Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2π)`.
  let Udom : Set (ℝ × ℝ) := Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi)
  have hNE_w : ∃ m : M, m ∈ V ∧
      Y m = otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, u ((r_in + r_out) / 2, (φ_a + φ_b) / 2)) ∧
      LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) m :=
    hU_on_V ((r_in + r_out) / 2, (φ_a + φ_b) / 2)
      ⟨⟨by linarith [hB.radii], by linarith [hB.radii]⟩,
       ⟨by linarith [hB.angles], by linarith [hB.angles, Real.pi_pos]⟩⟩
  let instNE : Nonempty M := ⟨Classical.choose hNE_w⟩
  let m_u : ℝ × ℝ → M := fun x => invFun Y (otherHalfBandMap (x.1, x.2, u x))
  have hm_u_spec : ∀ x ∈ Udom, Y (m_u x) = otherHalfBandMap (x.1, x.2, u x) ∧
      LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) (m_u x) := by
    intro x hx
    obtain ⟨m, _, hYm, hlocm⟩ := hU_on_V x hx
    have hmeq : m_u x = m := hEmb.injective ((invFun_eq ⟨m, hYm⟩).trans hYm.symm)
    rw [hmeq]; exact ⟨hYm, hlocm⟩
  have hm_u_cont : ContinuousOn m_u Udom := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (Y ∘ fun x : Udom => m_u x.1) := by
      have hEq : (Y ∘ fun x : Udom => m_u x.1) = fun x : Udom => otherHalfBandMap (x.1.1, x.1.2, u x.1) := by
        funext x; exact (hm_u_spec x.1 x.2).1
      rw [hEq]
      have hu_cont : ContinuousOn u Udom := hB.continuousU.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact otherHalfBandMap_continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (continuousOn_iff_continuous_domRestrict.mp hu_cont)))
    exact hEmb.isEmbedding.continuous_iff.mpr hcomp
  have hexists : ∀ q : N, ∃ σ_q : (ℝ × ℝ) → N,
      otherHalfBandPolarProj hB q ∈ Icc a b ×ˢ Icc c d →
        σ_q (otherHalfBandPolarProj hB q) = q ∧
        ContinuousOn σ_q (ball (otherHalfBandPolarProj hB q) r_pol) ∧
        ∀ w ∈ ball (otherHalfBandPolarProj hB q) r_pol,
          otherHalfBandPolarProj hB (σ_q w) = w ∧
          LocallyInjectiveAt (otherHalfBandPolarProj hB) (σ_q w) := by
    intro q
    by_cases hqK : otherHalfBandPolarProj hB q ∈ Icc a b ×ˢ Icc c d
    · set x₀ := otherHalfBandPolarProj hB q
      obtain ⟨hYq0, hx₀_coord, hπq0⟩ := otherHalfBandPolarProj_spatial hB q
      have hnorm_q : ‖spatialGraphProjection 0 1 (Y q.1)‖ ∈ Icc a' b' := by
        rw [hπq0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB.r_in_pos.trans hx₀_coord.1.1).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨by dsimp [a']; linarith [hqK.1.1, ha], by dsimp [b']; linarith [hqK.1.2, hb]⟩
      obtain ⟨σ_c, hσc0, hσc_cont, hσc_prop⟩ := hGraph q.1 q.2.1 q.2.2 hnorm_q
      let pol : ℝ × ℝ → ℂ := fun w => (w.1 : ℂ) * Complex.exp ((w.2 : ℂ) * I)
      have hpol_cont : Continuous pol :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hball_strip : ball x₀ r_pol ⊆ otherHalfBandStrip r_in r_out φ_a φ_b := fun w hw => by
        have hd : dist w x₀ < r_pol := mem_ball.mp hw
        have hr1 : |w.1 - x₀.1| < margin / 2 := by
          rw [← Real.dist_eq]; exact ((by rw [Prod.dist_eq]; exact le_max_left _ _ : dist w.1 x₀.1 ≤ dist w x₀)).trans_lt (hd.trans_le (min_le_left _ _))
        have hφ1 : |w.2 - x₀.2| < margin / 2 := by
          rw [← Real.dist_eq]; exact ((by rw [Prod.dist_eq]; exact le_max_right _ _ : dist w.2 x₀.2 ≤ dist w x₀)).trans_lt (hd.trans_le (min_le_left _ _))
        have hma : margin ≤ (a - r_in) / 2 := min_le_left _ _
        have hmb : margin ≤ (r_out - b) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hmc : margin ≤ (c - φ_a) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hmd : margin ≤ (φ_b - d) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have hr_abs := abs_lt.mp hr1
        have hφ_abs := abs_lt.mp hφ1
        exact ⟨⟨by linarith [hqK.1.1], by linarith [hqK.1.2]⟩,
          ⟨by linarith [hqK.2.1], by linarith [hqK.2.2]⟩⟩
      have hball_maps : MapsTo pol (ball x₀ r_pol) (ball (spatialGraphProjection 0 1 (Y q.1)) r_loc) := fun w hw => by
        rw [mem_ball, hπq0, dist_eq_norm]
        have hd : dist w x₀ < r_loc / (4 * (1 + b')) :=
          (mem_ball.mp hw).trans_le (min_le_right _ _)
        have hle := otherHalf_polar_map_dist_le (B := b') x₀ w
          (hB.r_in_pos.trans hx₀_coord.1.1).le (by dsimp [b']; linarith [hqK.1.2, hb])
        have hpos1 : (0 : ℝ) < 1 + b' := by linarith
        have hmul : 2 * (1 + b') * dist w x₀ < 2 * (1 + b') * (r_loc / (4 * (1 + b'))) :=
          mul_lt_mul_of_pos_left hd (by positivity)
        have hsimp : 2 * (1 + b') * (r_loc / (4 * (1 + b'))) = r_loc / 2 := by
          field_simp [hpos1.ne']; ring
        linarith
      let f : ℝ × ℝ → M := fun w => σ_c (pol w)
      have hf_cont : ContinuousOn f (ball x₀ r_pol) :=
        hσc_cont.comp hpol_cont.continuousOn hball_maps
      have hf0 : f x₀ = q.1 := by dsimp [f, pol]; rw [← hπq0]; exact hσc0
      -- Unique continuation of two maps `f₁, f₂ : ball x₀ r_pol → M` sharing horizontal projection `spatialGraphProjection 0 1 ∘ Y`.
      have hLiftEq : ∀ (f₁ f₂ : ℝ × ℝ → M),
          ContinuousOn f₁ (ball x₀ r_pol) → ContinuousOn f₂ (ball x₀ r_pol) →
          (∀ z ∈ ball x₀ r_pol, spatialGraphProjection 0 1 (Y (f₁ z)) = spatialGraphProjection 0 1 (Y (f₂ z))) →
          (∀ z ∈ ball x₀ r_pol, LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (f₁ z)) →
          ∀ {z₁ : ℝ × ℝ}, z₁ ∈ ball x₀ r_pol → f₁ z₁ = f₂ z₁ → f₁ x₀ = f₂ x₀ := by
        intro f₁ f₂ hc₁ hc₂ hsame hloc z₁ hz₁ hEq1
        let B := ball x₀ r_pol
        let instPreB : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball x₀ r_pol).isPreconnected
        let g₁ : B → M := fun z => f₁ z.1
        let g₂ : B → M := fun z => f₂ z.1
        have hg₁ : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp hc₁
        have hg₂ : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp hc₂
        let T : Set B := {z | g₁ z = g₂ z}
        have hTcl : IsClosed T := isClosed_eq hg₁ hg₂
        have hTop : IsOpen T := by
          rw [isOpen_iff_mem_nhds]
          intro z hz
          obtain ⟨O, hO, hOinj⟩ := hloc z.1 z.2
          have h1 : ∀ᶠ w in 𝓝 z, g₁ w ∈ O := hg₁.continuousAt.eventually_mem hO
          have hO' : O ∈ 𝓝 (g₂ z) := by have : g₁ z = g₂ z := hz; rw [← this]; exact hO
          have h2 : ∀ᶠ w in 𝓝 z, g₂ w ∈ O := hg₂.continuousAt.eventually_mem hO'
          filter_upwards [h1, h2] with w hw1 hw2
          exact hOinj hw1 hw2 (hsame w.1 w.2)
        have hTuniv : T = univ := IsClopen.eq_univ ⟨hTcl, hTop⟩ ⟨⟨z₁, hz₁⟩, hEq1⟩
        have hx₀T : (⟨x₀, mem_ball_self hr_pol_pos⟩ : B) ∈ T := by rw [hTuniv]; trivial
        exact hx₀T
      -- `f` avoids top sheet `m_u w` and bottom sheet `m_u (w.1, w.2 + 2π)` on `ball x₀ r_pol`!
      have hmiss_top : ∀ w ∈ ball x₀ r_pol, Y (f w) 2 ≠ u w := by
        intro w hw hEq2
        have hwS := hball_strip hw
        have hwU : w ∈ Udom := ⟨hwS.1, ⟨hwS.2.1, by linarith [hwS.2.2, Real.pi_pos]⟩⟩
        have hYeq : Y (f w) = Y (m_u w) := by
          rw [(hm_u_spec w hwU).1]
          have hpr := (hσc_prop (pol w) (hball_maps hw)).2.1
          ext i; fin_cases i
          · have hre := congrArg Complex.re hpr
            simpa [spatialGraphProjection, pol, otherHalfBandMap, Complex.mul_re,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using hre
          · have him := congrArg Complex.im hpr
            simpa [spatialGraphProjection, pol, otherHalfBandMap, Complex.mul_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using him
          · exact hEq2
        have hfw_eq : f w = m_u w := hEmb.injective hYeq
        have heq_all : m_u x₀ = f x₀ := hLiftEq m_u f
          (hm_u_cont.mono (fun z hz => ⟨(hball_strip hz).1, ⟨(hball_strip hz).2.1,
            by linarith [(hball_strip hz).2.2, Real.pi_pos]⟩⟩))
          hf_cont
          (fun z hz => by
            have hzS := hball_strip hz
            rw [(hm_u_spec z ⟨hzS.1, ⟨hzS.2.1, by linarith [hzS.2.2, Real.pi_pos]⟩⟩).1,
              spatialGraphProjection_otherHalfBandMap, (hσc_prop (pol z) (hball_maps hz)).2.1])
          (fun z hz =>
            (hm_u_spec z ⟨(hball_strip hz).1, ⟨(hball_strip hz).2.1,
              by linarith [(hball_strip hz).2.2, Real.pi_pos]⟩⟩).2)
          hw hfw_eq.symm
        have hq_top : Y q.1 = otherHalfBandMap (x₀.1, x₀.2, u x₀) := by
          rw [← hf0, ← heq_all]
          exact (hm_u_spec x₀ ⟨hx₀_coord.1, ⟨hx₀_coord.2.1.1, by linarith [hx₀_coord.2.1.2, Real.pi_pos]⟩⟩).1
        have hht : Y q.1 2 = u x₀ := by rw [hq_top]; rfl
        linarith [hx₀_coord.2.2.2]
      have hmiss_bot : ∀ w ∈ ball x₀ r_pol, Y (f w) 2 ≠ u (w.1, w.2 + 2 * Real.pi) := by
        intro w hw hEq2
        have hwS := hball_strip hw
        have hwU : (w.1, w.2 + 2 * Real.pi) ∈ Udom :=
          ⟨hwS.1, ⟨by linarith [hwS.2.1, Real.pi_pos], by linarith [hwS.2.2]⟩⟩
        have hYeq : Y (f w) = Y (m_u (w.1, w.2 + 2 * Real.pi)) := by
          rw [(hm_u_spec _ hwU).1]
          have hpr := (hσc_prop (pol w) (hball_maps hw)).2.1
          ext i; fin_cases i
          · have hre := congrArg Complex.re hpr
            simpa [spatialGraphProjection, pol, otherHalfBandMap, Complex.mul_re,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add_two_pi] using hre
          · have him := congrArg Complex.im hpr
            simpa [spatialGraphProjection, pol, otherHalfBandMap, Complex.mul_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_add_two_pi] using him
          · exact hEq2
        have hfw_eq : f w = m_u (w.1, w.2 + 2 * Real.pi) := hEmb.injective hYeq
        let shift : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + 2 * Real.pi)
        have hshift_cont : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
        let m_bot : ℝ × ℝ → M := fun z => m_u (shift z)
        have hm_bot_cont : ContinuousOn m_bot (ball x₀ r_pol) :=
          hm_u_cont.comp hshift_cont.continuousOn
            (fun z hz => ⟨(hball_strip hz).1, ⟨by dsimp [shift]; linarith [(hball_strip hz).2.1, Real.pi_pos],
              by dsimp [shift]; linarith [(hball_strip hz).2.2]⟩⟩)
        have heq_all : m_bot x₀ = f x₀ := hLiftEq m_bot f
          hm_bot_cont hf_cont
          (fun z hz => by
            have hzS := hball_strip hz
            have hzU : (z.1, z.2 + 2 * Real.pi) ∈ Udom :=
              ⟨hzS.1, ⟨by linarith [hzS.2.1, Real.pi_pos], by linarith [hzS.2.2]⟩⟩
            dsimp only [m_bot, shift]
            rw [(hm_u_spec _ hzU).1, spatialGraphProjection_otherHalfBandMap,
              (hσc_prop (pol z) (hball_maps hz)).2.1]
            dsimp [pol]; congr 1; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
          (fun z hz =>
            (hm_u_spec (z.1, z.2 + 2 * Real.pi) ⟨(hball_strip hz).1,
              ⟨by linarith [(hball_strip hz).2.1, Real.pi_pos], by linarith [(hball_strip hz).2.2]⟩⟩).2)
          hw hfw_eq.symm
        have hq_bot : Y q.1 = otherHalfBandMap (x₀.1, x₀.2 + 2 * Real.pi, u (x₀.1, x₀.2 + 2 * Real.pi)) := by
          rw [← hf0, ← heq_all]
          exact (hm_u_spec (x₀.1, x₀.2 + 2 * Real.pi)
            ⟨hx₀_coord.1, ⟨by linarith [hx₀_coord.2.1.1, Real.pi_pos], by linarith [hx₀_coord.2.1.2]⟩⟩).1
        have hht : Y q.1 2 = u (x₀.1, x₀.2 + 2 * Real.pi) := by rw [hq_bot]; rfl
        linarith [hx₀_coord.2.2.1]
      -- By connectedness of `ball x₀ r_pol`, `u(w.1, w.2 + 2π) < Y(f w) 2 < u w` everywhere on the ball!
      have hin_coord : ∀ w ∈ ball x₀ r_pol,
          (w.1, w.2, Y (f w) 2) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u ∧
          Y (f w) = otherHalfBandMap (w.1, w.2, Y (f w) 2) := by
        have hY2_cont : ContinuousOn (fun w => Y (f w) 2) (ball x₀ r_pol) :=
          ((continuous_apply (2 : Fin 3)).comp hEmb.continuous).comp_continuousOn hf_cont
        have hu_top_cont : ContinuousOn u (ball x₀ r_pol) :=
          hB.continuousU.mono (fun w hw => ⟨Ioo_subset_Icc_self (hball_strip hw).1,
            ⟨(hball_strip hw).2.1.le, by linarith [(hball_strip hw).2.2, Real.pi_pos]⟩⟩)
        let shift : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, w.2 + 2 * Real.pi)
        have hshift_cont : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
        have hu_bot_cont : ContinuousOn (fun w : ℝ × ℝ => u (w.1, w.2 + 2 * Real.pi)) (ball x₀ r_pol) :=
          hB.continuousU.comp hshift_cont.continuousOn
            (fun w hw => ⟨Ioo_subset_Icc_self (hball_strip hw).1,
              ⟨by dsimp [shift]; linarith [(hball_strip hw).2.1, Real.pi_pos],
               by dsimp [shift]; linarith [(hball_strip hw).2.2]⟩⟩)
        intro w hw
        have hwS := hball_strip hw
        have hmap_w : Y (f w) = otherHalfBandMap (w.1, w.2, Y (f w) 2) := by
          have hpr := (hσc_prop (pol w) (hball_maps hw)).2.1
          ext i; fin_cases i
          · have hre := congrArg Complex.re hpr
            simpa [spatialGraphProjection, pol, otherHalfBandMap, Complex.mul_re,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using hre
          · have him := congrArg Complex.im hpr
            simpa [spatialGraphProjection, pol, otherHalfBandMap, Complex.mul_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using him
          · rfl
        refine ⟨⟨hwS.1, hwS.2, ?_, ?_⟩, hmap_w⟩
        · by_contra hle; push Not at hle
          have him := (convex_ball x₀ r_pol).isPreconnected.image (fun z => Y (f z) 2 - u (z.1, z.2 + 2 * Real.pi))
            (hY2_cont.sub hu_bot_cont)
          have h0 : (0 : ℝ) ∈ Icc (Y (f w) 2 - u (w.1, w.2 + 2 * Real.pi))
              (Y (f x₀) 2 - u (x₀.1, x₀.2 + 2 * Real.pi)) :=
            ⟨sub_nonpos.mpr hle, (sub_pos.mpr (by rw [hf0]; exact hx₀_coord.2.2.1)).le⟩
          obtain ⟨z, hz, hz0⟩ := him.Icc_subset ⟨w, hw, rfl⟩ ⟨x₀, mem_ball_self hr_pol_pos, rfl⟩ h0
          exact hmiss_bot z hz (sub_eq_zero.mp hz0)
        · by_contra hle; push Not at hle
          have him := (convex_ball x₀ r_pol).isPreconnected.image (fun z => u z - Y (f z) 2)
            (hu_top_cont.sub hY2_cont)
          have h0 : (0 : ℝ) ∈ Icc (u w - Y (f w) 2) (u x₀ - Y (f x₀) 2) :=
            ⟨sub_nonpos.mpr hle, (sub_pos.mpr (by rw [hf0]; exact hx₀_coord.2.2.2)).le⟩
          obtain ⟨z, hz, hz0⟩ := him.Icc_subset ⟨w, hw, rfl⟩ ⟨x₀, mem_ball_self hr_pol_pos, rfl⟩ h0
          exact hmiss_top z hz (sub_eq_zero.mp hz0).symm
      classical
      let σ_q : (ℝ × ℝ) → N := fun w =>
        if hw : w ∈ ball x₀ r_pol then
          ⟨f w, (hσc_prop (pol w) (hball_maps hw)).1,
            ⟨(w.1, w.2, Y (f w) 2), (hin_coord w hw).1, (hin_coord w hw).2.symm⟩⟩
        else q
      refine ⟨σ_q, fun _ => ⟨?_, ?_, ?_⟩⟩
      · apply Subtype.ext
        dsimp only [σ_q]; split_ifs with hc
        · exact hf0
        · exact absurd (mem_ball_self hr_pol_pos) hc
      · intro w hw
        have heq_nhd : (fun z => (σ_q z).1) =ᶠ[𝓝 w] f := by
          filter_upwards [isOpen_ball.mem_nhds hw] with z hz
          dsimp only [σ_q]; split_ifs; rfl
        have h1 : ContinuousAt (fun z => (σ_q z).1) w :=
          (hf_cont.continuousAt (isOpen_ball.mem_nhds hw)).congr heq_nhd.symm
        exact ContinuousAt.continuousWithinAt (tendsto_subtype_rng.mpr h1)
      · intro w hw
        have hσw_val : (σ_q w).1 = f w := by
          dsimp only [σ_q]; split_ifs; rfl
        have hproj : otherHalfBandPolarProj hB (σ_q w) = w :=
          otherHalfBandPolarProj_eq hB (σ_q w) (hin_coord w hw).1 (by rw [hσw_val]; exact (hin_coord w hw).2)
        refine ⟨hproj, ?_⟩
        obtain ⟨O, hO_nhds, hO_inj⟩ := (hσc_prop (pol w) (hball_maps hw)).2.2
        have hO_nhds' : O ∈ 𝓝 (σ_q w).1 := by rwa [hσw_val]
        refine ⟨(Subtype.val : N → M) ⁻¹' O, continuous_subtype_val.continuousAt hO_nhds', ?_⟩
        intro q₁ hq₁ q₂ hq₂ hEq
        apply Subtype.ext
        refine hO_inj hq₁ hq₂ ?_
        have hs1 := (otherHalfBandPolarProj_spatial hB q₁).2.2
        have hs2 := (otherHalfBandPolarProj_spatial hB q₂).2.2
        change spatialGraphProjection 0 1 (Y q₁.1) = spatialGraphProjection 0 1 (Y q₂.1)
        rw [hs1, hs2, hEq]
    · exact ⟨fun _ => q, fun h => absurd h hqK⟩
  choose σ hσ using hexists
  exact ⟨r_pol, hr_pol_pos, σ, hσ⟩

/-! ### 3. Exhaustion of the open strip: every component is a global graph -/

/-- **Prop II.1.3(a) component theorem:** every connected component of `E₁ ∩ Y '' V` is a single
continuous graph over the full open strip `(r_in, r_out) × (φ_a, φ_b)`. -/
theorem otherHalf_propII13a_component_graph
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hEmb : IsClosedEmbedding Y) {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hU_on_V : ∀ x ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      ∃ m ∈ V, Y m = otherHalfBandMap (x.1, x.2, u x) ∧
        LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) m)
    (hLoc : OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u) :
    ∀ p ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V,
      ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
        (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
          u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
        connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) p =
          otherHalfStripGraph r_in r_out φ_a φ_b g := by
  let N := {m : M // m ∈ V ∧ Y m ∈ otherHalfBandSpace r_in r_out φ_a φ_b u}
  let πN : N → ℝ × ℝ := otherHalfBandPolarProj hB
  let S := otherHalfBandStrip r_in r_out φ_a φ_b
  -- Global lift on any compact sub-rectangle `K = Icc a b ×ˢ Icc c d ⊆ S` containing `πN q₀`.
  have hRectLift : ∀ (q₀ : N) (a b c d : ℝ), r_in < a → a ≤ b → b < r_out →
      φ_a < c → c ≤ d → d < φ_b → πN q₀ ∈ Icc a b ×ˢ Icc c d →
      ∃ φ : ℝ × ℝ → N, ContinuousOn φ (Icc a b ×ˢ Icc c d) ∧
        (∀ x ∈ Icc a b ×ˢ Icc c d, πN (φ x) = x ∧ LocallyInjectiveAt πN (φ x)) ∧
        φ (πN q₀) = q₀ := by
    intro q₀ a b c d ha hab hb hc hcd hd hq₀K
    obtain ⟨r_pol, hr_pol_pos, σ, hσ⟩ := otherHalf_propII13a_polar_section hEmb hB hU_on_V hLoc
      ha hab hb hc hcd hd
    have hK_conv : Convex ℝ (Icc a b ×ˢ Icc c d) := (convex_Icc a b).prod (convex_Icc c d)
    have hK_bdd : Bornology.IsBounded (Icc a b ×ˢ Icc c d) :=
      (isCompact_Icc.prod isCompact_Icc).isBounded
    obtain ⟨φ, hφ_cont, hφ_prop, hφ0⟩ := convex_exhaustion_lift
      (π := πN) (K := Icc a b ×ˢ Icc c d) hK_conv hK_bdd hq₀K rfl
      (r := r_pol) (s := r_pol / 2) (half_pos hr_pol_pos) (half_lt_self hr_pol_pos)
      (Good := fun q => πN q ∈ Icc a b ×ˢ Icc c d) hq₀K σ
      (fun q hq => (hσ q hq).1)
      (fun q hq => (hσ q hq).2.1)
      (fun q hq w hw => ((hσ q hq).2.2 w hw).1)
      (fun q hq w hw => ((hσ q hq).2.2 w hw).2)
      (fun _ ψ _ hlift _ _ _ u hu => by rw [hlift u (convex_ball_step_subset_thickening hK_conv hq₀K
        (by positivity) hr_pol_pos (half_lt_self hr_pol_pos) hu)]; exact hu.1)
    refine ⟨φ, hφ_cont, fun x hx => ⟨(hφ_prop x hx).1, ?_⟩, hφ0⟩
    have h1 := ((hσ (φ x) (hφ_prop x hx).2).2.2 (πN (φ x)) (mem_ball_self hr_pol_pos)).2
    rwa [(hσ (φ x) (hφ_prop x hx).2).1] at h1
  intro p ⟨hpE, m₀, hm₀V, hYm₀⟩
  let q₀ : N := ⟨m₀, hm₀V, hYm₀.symm ▸ hpE⟩
  set x₀ := πN q₀
  have hx₀S : x₀ ∈ S :=
    let h := (otherHalfBandPolarProj_spatial hB q₀).2.1; ⟨h.1, h.2.1⟩
  -- For any `x ∈ S`, choose the bounding rectangle containing both `x₀` and `x` and lift.
  have hExBox : ∀ x ∈ S, ∃ a b c d : ℝ, r_in < a ∧ a ≤ b ∧ b < r_out ∧
      φ_a < c ∧ c ≤ d ∧ d < φ_b ∧ x₀ ∈ Icc a b ×ˢ Icc c d ∧ x ∈ Icc a b ×ˢ Icc c d := by
    intro x hx
    refine ⟨min x₀.1 x.1, max x₀.1 x.1, min x₀.2 x.2, max x₀.2 x.2,
      lt_min hx₀S.1.1 hx.1.1, min_le_max, max_lt hx₀S.1.2 hx.1.2,
      lt_min hx₀S.2.1 hx.2.1, min_le_max, max_lt hx₀S.2.2 hx.2.2,
      ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩,
      ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩⟩
  have hUnique : ∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) (φ₁ φ₂ : ℝ × ℝ → N),
      ContinuousOn φ₁ (Icc a₁ b₁ ×ˢ Icc c₁ d₁) → ContinuousOn φ₂ (Icc a₂ b₂ ×ˢ Icc c₂ d₂) →
      (∀ x ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁, πN (φ₁ x) = x ∧ LocallyInjectiveAt πN (φ₁ x)) →
      (∀ x ∈ Icc a₂ b₂ ×ˢ Icc c₂ d₂, πN (φ₂ x) = x) →
      x₀ ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁ → x₀ ∈ Icc a₂ b₂ ×ˢ Icc c₂ d₂ →
      φ₁ x₀ = q₀ → φ₂ x₀ = q₀ →
      ∀ x ∈ (Icc a₁ b₁ ×ˢ Icc c₁ d₁) ∩ (Icc a₂ b₂ ×ˢ Icc c₂ d₂), φ₁ x = φ₂ x := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ φ₁ φ₂ hc₁ hc₂ hp₁ hp₂ hx₁ hx₂ h0₁ h0₂ x hx
    exact lift_eqOn_of_isPreconnected
      (((convex_Icc a₁ b₁).prod (convex_Icc c₁ d₁)).inter
        ((convex_Icc a₂ b₂).prod (convex_Icc c₂ d₂))).isPreconnected
      (hc₁.mono inter_subset_left) (hc₂.mono inter_subset_right)
      (fun w hw => (hp₁ w hw.1).1.trans (hp₂ w hw.2).symm)
      (fun w hw => (hp₁ w hw.1).2) ⟨hx₁, hx₂⟩ (h0₁.trans h0₂.symm) hx
  -- Patch lifts over all compact sub-rectangles into a global continuous lift `Φ : ℝ × ℝ → N` on `S`.
  have hexPt : ∀ x : ℝ × ℝ, ∃ q : N, x ∈ S →
      ∀ (a b c d : ℝ) (φ : ℝ × ℝ → N),
        ContinuousOn φ (Icc a b ×ˢ Icc c d) →
        (∀ w ∈ Icc a b ×ˢ Icc c d, πN (φ w) = w ∧ LocallyInjectiveAt πN (φ w)) →
        x₀ ∈ Icc a b ×ˢ Icc c d → x ∈ Icc a b ×ˢ Icc c d → φ x₀ = q₀ → φ x = q := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, hx₀K, hxK⟩ := hExBox x hx
      obtain ⟨φ₀, hφ₀c, hφ₀p, hφ₀0⟩ := hRectLift q₀ a b c d ha hab hb hc hcd hd hx₀K
      refine ⟨φ₀ x, fun _ a' b' c' d' φ' hφ'c hφ'p hx₀K' hxK' hφ'0 => ?_⟩
      exact hUnique a' b' c' d' a b c d φ' φ₀ hφ'c hφ₀c hφ'p (fun w hw => (hφ₀p w hw).1)
        hx₀K' hx₀K hφ'0 hφ₀0 x ⟨hxK', hxK⟩
    · exact ⟨q₀, fun h => absurd h hx⟩
  choose Φ hΦ using hexPt
  have hΦ_rect : ∀ (a b c d : ℝ), r_in < a → a ≤ b → b < r_out →
      φ_a < c → c ≤ d → d < φ_b → x₀ ∈ Icc a b ×ˢ Icc c d →
      ∃ φ : ℝ × ℝ → N, ContinuousOn φ (Icc a b ×ˢ Icc c d) ∧
        (∀ x ∈ Icc a b ×ˢ Icc c d, φ x = Φ x ∧ πN (Φ x) = x ∧ LocallyInjectiveAt πN (Φ x)) := by
    intro a b c d ha hab hb hc hcd hd hx₀K
    obtain ⟨φ, hφc, hφp, hφ0⟩ := hRectLift q₀ a b c d ha hab hb hc hcd hd hx₀K
    refine ⟨φ, hφc, fun x hx => ?_⟩
    have hxS : x ∈ S := ⟨⟨ha.trans_le hx.1.1, hx.1.2.trans_lt hb⟩,
      ⟨hc.trans_le hx.2.1, hx.2.2.trans_lt hd⟩⟩
    have heq : φ x = Φ x := hΦ x hxS a b c d φ hφc hφp hx₀K hx hφ0
    exact ⟨heq, heq ▸ (hφp x hx).1, heq ▸ (hφp x hx).2⟩
  have hΦ_cont : ContinuousOn Φ S := by
    intro x hx
    let a : ℝ := (r_in + min x₀.1 x.1) / 2
    let b : ℝ := (max x₀.1 x.1 + r_out) / 2
    let c : ℝ := (φ_a + min x₀.2 x.2) / 2
    let d : ℝ := (max x₀.2 x.2 + φ_b) / 2
    have ha : r_in < a := by dsimp [a]; linarith [lt_min hx₀S.1.1 hx.1.1]
    have hb : b < r_out := by dsimp [b]; linarith [max_lt hx₀S.1.2 hx.1.2]
    have hab : a ≤ b := by dsimp [a, b]; linarith [min_le_max (a := x₀.1) (b := x.1), lt_min hx₀S.1.1 hx.1.1, max_lt hx₀S.1.2 hx.1.2]
    have hc : φ_a < c := by dsimp [c]; linarith [lt_min hx₀S.2.1 hx.2.1]
    have hd : d < φ_b := by dsimp [d]; linarith [max_lt hx₀S.2.2 hx.2.2]
    have hcd : c ≤ d := by dsimp [c, d]; linarith [min_le_max (a := x₀.2) (b := x.2), lt_min hx₀S.2.1 hx.2.1, max_lt hx₀S.2.2 hx.2.2]
    have hx₀K : x₀ ∈ Icc a b ×ˢ Icc c d :=
      ⟨⟨by dsimp [a]; linarith [min_le_left x₀.1 x.1, lt_min hx₀S.1.1 hx.1.1],
        by dsimp [b]; linarith [le_max_left x₀.1 x.1, max_lt hx₀S.1.2 hx.1.2]⟩,
       ⟨by dsimp [c]; linarith [min_le_left x₀.2 x.2, lt_min hx₀S.2.1 hx.2.1],
        by dsimp [d]; linarith [le_max_left x₀.2 x.2, max_lt hx₀S.2.2 hx.2.2]⟩⟩
    have hx_open : x ∈ Ioo a b ×ˢ Ioo c d :=
      ⟨⟨by dsimp [a]; linarith [min_le_right x₀.1 x.1, lt_min hx₀S.1.1 hx.1.1],
        by dsimp [b]; linarith [le_max_right x₀.1 x.1, max_lt hx₀S.1.2 hx.1.2]⟩,
       ⟨by dsimp [c]; linarith [min_le_right x₀.2 x.2, lt_min hx₀S.2.1 hx.2.1],
        by dsimp [d]; linarith [le_max_right x₀.2 x.2, max_lt hx₀S.2.2 hx.2.2]⟩⟩
    obtain ⟨φ, hφc, hφ_eq⟩ := hΦ_rect a b c d ha hab hb hc hcd hd hx₀K
    have hnhd : Icc a b ×ˢ Icc c d ∈ 𝓝 x :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx_open)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hEq_ev : φ =ᶠ[𝓝 x] Φ := by
      filter_upwards [hnhd] with w hw; exact (hφ_eq w hw).1
    exact ((hφc.continuousAt hnhd).congr hEq_ev).continuousWithinAt
  have hΦ_prop : ∀ x ∈ S, πN (Φ x) = x ∧ LocallyInjectiveAt πN (Φ x) := by
    intro x hx
    obtain ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, hx₀K, hxK⟩ := hExBox x hx
    obtain ⟨_, _, hφ_eq⟩ := hΦ_rect a b c d ha hab hb hc hcd hd hx₀K
    exact (hφ_eq x hxK).2
  have hΦ0 : Φ x₀ = q₀ := by
    obtain ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, hx₀K, _⟩ := hExBox x₀ hx₀S
    obtain ⟨φ, hφc, hφp, hφ0⟩ := hRectLift q₀ a b c d ha hab hb hc hcd hd hx₀K
    exact (hΦ x₀ hx₀S a b c d φ hφc hφp hx₀K hx₀K hφ0).symm.trans hφ0
  -- Define `g(x) := Y (Φ x).1 2`.
  let instNE : Nonempty M := ⟨m₀⟩
  let g : ℝ × ℝ → ℝ := fun x => Y (Φ x).1 2
  have hg_cont : ContinuousOn g S :=
    ((continuous_apply (2 : Fin 3)).comp (hEmb.continuous.comp continuous_subtype_val)).comp_continuousOn hΦ_cont
  have hg_between : ∀ x ∈ S, u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x := by
    intro x hx
    have hsp := (otherHalfBandPolarProj_spatial hB (Φ x)).2.1
    change (πN (Φ x) |>.1, πN (Φ x) |>.2, Y (Φ x).1 2) ∈ _ at hsp
    rw [(hΦ_prop x hx).1] at hsp
    exact hsp.2.2
  have him_eq : (fun q : N => Y q.1) '' (Φ '' S) = otherHalfStripGraph r_in r_out φ_a φ_b g := by
    ext P
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have hsp := (otherHalfBandPolarProj_spatial hB (Φ x)).1
      change Y (Φ x).1 = otherHalfBandMap (πN (Φ x) |>.1, πN (Φ x) |>.2, Y (Φ x).1 2) at hsp
      rw [(hΦ_prop x hx).1] at hsp
      exact hsp.symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
      have hsp := (otherHalfBandPolarProj_spatial hB (Φ x)).1
      change Y (Φ x).1 = otherHalfBandMap (πN (Φ x) |>.1, πN (Φ x) |>.2, Y (Φ x).1 2) at hsp
      rw [(hΦ_prop x hx).1] at hsp
      exact hsp
  -- Show `Φ '' S` is clopen and connected in `N`, hence its image under `Y` is the connected component of `p`!
  have hΦS_open : IsOpen (Φ '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨O, hO_nhds, hO_inj⟩ := (hΦ_prop x hx).2
    have hπ_cont : Continuous πN := otherHalfBandPolarProj_continuous hEmb.continuous hB
    have hΦ_at : ContinuousAt Φ x := hΦ_cont.continuousAt ((otherHalfBandStrip_isOpen r_in r_out φ_a φ_b).mem_nhds hx)
    have hW_nhds : (Φ ⁻¹' O) ∩ S ∈ 𝓝 x :=
      Filter.inter_mem (hΦ_at.preimage_mem_nhds hO_nhds) ((otherHalfBandStrip_isOpen r_in r_out φ_a φ_b).mem_nhds hx)
    have hnhd_q : O ∩ πN ⁻¹' ((Φ ⁻¹' O) ∩ S) ∈ 𝓝 (Φ x) :=
      Filter.inter_mem hO_nhds (hπ_cont.continuousAt (by rw [(hΦ_prop x hx).1]; exact hW_nhds))
    refine Filter.mem_of_superset hnhd_q ?_
    rintro q ⟨hqO, hqΦO, hqS⟩
    have heq : q = Φ (πN q) :=
      hO_inj hqO hqΦO ((hΦ_prop (πN q) hqS).1.symm)
    exact ⟨πN q, hqS, heq.symm⟩
  have hΦS_closed : IsClosed (Φ '' S) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hqnot
    set xq := πN q
    have hxqS : xq ∈ S :=
      let h := (otherHalfBandPolarProj_spatial hB q).2.1; ⟨h.1, h.2.1⟩
    have hne : q ≠ Φ xq := fun h => hqnot ⟨xq, hxqS, h.symm⟩
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hqU₁, hΦU₂, hdisj⟩ := t2_separation hne
    have hπ_cont : Continuous πN := otherHalfBandPolarProj_continuous hEmb.continuous hB
    have hΦ_at : ContinuousAt Φ xq := hΦ_cont.continuousAt ((otherHalfBandStrip_isOpen r_in r_out φ_a φ_b).mem_nhds hxqS)
    have hW : Φ ⁻¹' U₂ ∈ 𝓝 xq := hΦ_at.preimage_mem_nhds (hU₂o.mem_nhds hΦU₂)
    refine Filter.mem_of_superset (Filter.inter_mem (hU₁o.mem_nhds hqU₁) (hπ_cont.continuousAt hW)) ?_
    rintro q' ⟨hq'U₁, hq'U₂⟩ ⟨x', hx'S, rfl⟩
    rw [mem_preimage, mem_preimage, (hΦ_prop x' hx'S).1] at hq'U₂
    exact Set.disjoint_left.mp hdisj hq'U₁ hq'U₂
  -- Transfer clopen + connected from `N` to `E₁ ∩ Y '' V` via the homeomorphism `q ↦ Y q.1`.
  let E_V := otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V
  let G := otherHalfStripGraph r_in r_out φ_a φ_b g
  have hG_conn : IsPreconnected G := by
    dsimp only [G]; rw [← him_eq]
    exact ((otherHalfBandStrip_isConnected hB.radii hB.angles).isPreconnected.image Φ hΦ_cont).image
      (fun q : N => Y q.1) (hEmb.continuous.comp continuous_subtype_val).continuousOn
  have hG_sub : G ⊆ E_V := by
    dsimp only [G]; rw [← him_eq]; rintro _ ⟨q, -, rfl⟩; exact ⟨q.2.2, q.1, q.2.1, rfl⟩
  have hp_G : p ∈ G := by
    dsimp only [G]; rw [← him_eq]; exact ⟨q₀, ⟨x₀, hx₀S, hΦ0⟩, hYm₀⟩
  have hsub_comp : G ⊆ connectedComponentIn E_V p :=
    hG_conn.subset_connectedComponentIn hp_G hG_sub
  have hcomp_sub : connectedComponentIn E_V p ⊆ G := by
    have hmap_cont : ContinuousOn (fun P : Fin 3 → ℝ => invFun Y P) E_V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous (Y ∘ fun P : E_V => invFun Y P.1) := by
        have hEq : (Y ∘ fun P : E_V => invFun Y P.1) = Subtype.val := by
          funext ⟨_, _, m, _, hYm⟩; exact invFun_eq ⟨m, hYm⟩
        rw [hEq]; exact continuous_subtype_val
      exact hEmb.isEmbedding.continuous_iff.mpr hcomp
    let toN : E_V → N := fun P =>
      ⟨invFun Y P.1, by
        obtain ⟨_, m, hmV, hYm⟩ := P.2
        have hEq : invFun Y P.1 = m := hEmb.injective ((invFun_eq ⟨m, hYm⟩).trans hYm.symm)
        rwa [hEq],
      by
        obtain ⟨hPE, m, _, hYm⟩ := P.2
        rwa [invFun_eq ⟨m, hYm⟩]⟩
    have htoN_cont : Continuous toN :=
      (continuousOn_iff_continuous_domRestrict.mp hmap_cont).subtype_mk _
    have hUopen : IsOpen (toN ⁻¹' (Φ '' S)) := hΦS_open.preimage htoN_cont
    have hVopen : IsOpen (toN ⁻¹' (Φ '' S)ᶜ) := hΦS_closed.isOpen_compl.preimage htoN_cont
    rw [isOpen_induced_iff] at hUopen hVopen
    obtain ⟨OU, hOU_open, hOU_eq⟩ := hUopen
    obtain ⟨OV, hOV_open, hOV_eq⟩ := hVopen
    have hC_sub_union : connectedComponentIn E_V p ⊆ OU ∪ OV := by
      intro P hP
      have hPE : P ∈ E_V := connectedComponentIn_subset _ _ hP
      by_cases hmem : toN ⟨P, hPE⟩ ∈ Φ '' S
      · left
        have h1 : (⟨P, hPE⟩ : E_V) ∈ (Subtype.val : E_V → Fin 3 → ℝ) ⁻¹' OU := by rwa [hOU_eq]
        exact h1
      · right
        have h1 : (⟨P, hPE⟩ : E_V) ∈ (Subtype.val : E_V → Fin 3 → ℝ) ⁻¹' OV := by rwa [hOV_eq]
        exact h1
    have hC_disj : Disjoint (connectedComponentIn E_V p ∩ OU) (connectedComponentIn E_V p ∩ OV) := by
      rw [Set.disjoint_left]
      rintro P ⟨hP, hPOU⟩ ⟨_, hPOV⟩
      have hPE : P ∈ E_V := connectedComponentIn_subset _ _ hP
      have h1 : toN ⟨P, hPE⟩ ∈ Φ '' S := by
        have : (⟨P, hPE⟩ : E_V) ∈ (Subtype.val : E_V → Fin 3 → ℝ) ⁻¹' OU := hPOU
        rwa [hOU_eq] at this
      have h2 : toN ⟨P, hPE⟩ ∈ (Φ '' S)ᶜ := by
        have : (⟨P, hPE⟩ : E_V) ∈ (Subtype.val : E_V → Fin 3 → ℝ) ⁻¹' OV := hPOV
        rwa [hOV_eq] at this
      exact h2 h1
    have hp_in_OU : p ∈ OU := by
      have htoNp : toN ⟨p, ⟨hpE, m₀, hm₀V, hYm₀⟩⟩ = q₀ :=
        Subtype.ext (hEmb.injective ((invFun_eq ⟨m₀, hYm₀⟩).trans hYm₀.symm))
      have h1 : (⟨p, ⟨hpE, m₀, hm₀V, hYm₀⟩⟩ : E_V) ∈ toN ⁻¹' (Φ '' S) := by
        rw [mem_preimage, htoNp]; exact ⟨x₀, hx₀S, hΦ0⟩
      rw [← hOU_eq] at h1
      exact h1
    have hC_sub_OU : connectedComponentIn E_V p ⊆ OU := by
      intro P hP
      by_contra hnotOU
      have hPOV : P ∈ OV := (hC_sub_union hP).resolve_left hnotOU
      obtain ⟨Q, hQC, hQOU, hQOV⟩ := isPreconnected_connectedComponentIn OU OV hOU_open hOV_open
        hC_sub_union ⟨p, mem_connectedComponentIn ⟨hpE, m₀, hm₀V, hYm₀⟩, hp_in_OU⟩ ⟨P, hP, hPOV⟩
      exact Set.disjoint_left.mp hC_disj ⟨hQC, hQOU⟩ ⟨hQC, hQOV⟩
    intro P hP
    have hPE : P ∈ E_V := connectedComponentIn_subset _ _ hP
    have hPOU : P ∈ OU := hC_sub_OU hP
    have hmemN : toN ⟨P, hPE⟩ ∈ Φ '' S := by
      have : (⟨P, hPE⟩ : E_V) ∈ (Subtype.val : E_V → Fin 3 → ℝ) ⁻¹' OU := hPOU
      rwa [hOU_eq] at this
    dsimp only [G]; rw [← him_eq]
    refine ⟨toN ⟨P, hPE⟩, hmemN, ?_⟩
    obtain ⟨_, m, _, hYm⟩ := hPE
    exact invFun_eq ⟨m, hYm⟩
  exact ⟨g, hg_cont, hg_between, Subset.antisymm hcomp_sub hsub_comp⟩

/-! ### 4. Main Theorem: Node D4 = CM IV Proposition II.1.3(a) -/

/-- **Node D4 (CM IV Proposition II.1.3(a)):**
Under CM I Theorem III.2.4 local horizontal graphicality on `E₁ ∩ Y '' V`, if `frontier V` misses
the reference vertical segment `{otherHalfBandMap (x_*.1, x_*.2, t) | t ∈ [u(x_*.1, x_*.2+2π), u(x_*)]}`
(for instance whenever `frontier V` lies outside `closedBall 0 r_out`), then:
1. Every connected component of `E₁ ∩ Y '' V` is a single continuous graph over `(r_in, r_out) × (φ_a, φ_b)`;
2. There are **finitely many** components (`m : ℕ`), strictly ordered `g 0 > g 1 > … > g (m - 1)`
   (`OtherHalfOrderedSheets r_in r_out φ_a φ_b u g`), whose union is all of `E₁ ∩ Y '' V`. -/
theorem otherHalf_propII13a
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hEmb : IsClosedEmbedding Y) {V : Set M}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hU_on_V : ∀ x ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      ∃ m ∈ V, Y m = otherHalfBandMap (x.1, x.2, u x) ∧
        LocallyInjectiveAt (fun q => spatialGraphProjection 0 1 (Y q)) m)
    (hLoc : OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u)
    (hFr_away : ∀ q ∈ frontier V, ∀ t ∈ Icc (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2 + 2 * Real.pi))
        (u ((r_in + r_out) / 2, (φ_a + φ_b) / 2)),
      Y q ≠ otherHalfBandMap ((r_in + r_out) / 2, (φ_a + φ_b) / 2, t)) :
    (∀ p ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V,
      ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
        (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
          u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
        connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) p =
          otherHalfStripGraph r_in r_out φ_a φ_b g) ∧
    (∃ (m : ℕ) (g : Fin m → ℝ × ℝ → ℝ),
      OtherHalfOrderedSheets r_in r_out φ_a φ_b u g ∧
      otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V =
        ⋃ i : Fin m, otherHalfStripGraph r_in r_out φ_a φ_b (g i)) := by
  have hpartA := otherHalf_propII13a_component_graph hEmb hB hU_on_V hLoc
  refine ⟨hpartA, ?_⟩
  -- Compact discrete fiber over the reference point `xs = ((r_in + r_out)/2, (φ_a + φ_b)/2)`!
  let ρs : ℝ := (r_in + r_out) / 2
  let φs : ℝ := (φ_a + φ_b) / 2
  have hρs : ρs ∈ Ioo r_in r_out := ⟨by dsimp [ρs]; linarith [hB.radii], by dsimp [ρs]; linarith [hB.radii]⟩
  have hφs : φs ∈ Ioo φ_a φ_b := ⟨by dsimp [φs]; linarith [hB.angles], by dsimp [φs]; linarith [hB.angles]⟩
  have hxs : (ρs, φs) ∈ otherHalfBandStrip r_in r_out φ_a φ_b := ⟨hρs, hφs⟩
  let t_lo : ℝ := u (ρs, φs + 2 * Real.pi)
  let t_hi : ℝ := u (ρs, φs)
  let Ls : Set (Fin 3 → ℝ) := (fun t : ℝ => otherHalfBandMap (ρs, φs, t)) '' Icc t_lo t_hi
  have hL_comp : IsCompact Ls :=
    isCompact_Icc.image (otherHalfBandMap_continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  let Ks : Set M := closure V ∩ Y ⁻¹' Ls
  have hK_comp : IsCompact Ks :=
    (hEmb.isCompact_preimage hL_comp).of_isClosed_subset
      (isClosed_closure.inter (hL_comp.isClosed.preimage hEmb.continuous)) inter_subset_right
  -- Every point of `Ks` has `LocallyInjectiveAt (spatialGraphProjection 0 1 ∘ Y)`, hence is isolated in `Ks`.
  have hK_iso : ∀ q ∈ Ks, ∃ O : Set M, IsOpen O ∧ q ∈ O ∧ O ∩ Ks ⊆ {q} := by
    intro q ⟨hqcl, t, htIcc, hYqt⟩
    have hqV : q ∈ V := by
      by_contra hnot
      have hqfr : q ∈ frontier V := ⟨hqcl, fun h => hnot (interior_subset h)⟩
      exact hFr_away q hqfr t htIcc hYqt.symm
    have hloc_q : LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) q := by
      by_cases hlo : t = t_lo
      · have hU_pt : (ρs, φs + 2 * Real.pi) ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi) :=
          ⟨hρs, ⟨by linarith [hφs.1, Real.pi_pos], by linarith [hφs.2]⟩⟩
        obtain ⟨m, _, hYm, hlm⟩ := hU_on_V _ hU_pt
        have hYeq : Y q = Y m := by
          rw [← hYqt, hYm, hlo]
          ext i; fin_cases i
          · change ρs * Real.cos φs = ρs * Real.cos (φs + 2 * Real.pi); rw [Real.cos_add_two_pi]
          · change ρs * Real.sin φs = ρs * Real.sin (φs + 2 * Real.pi); rw [Real.sin_add_two_pi]
          · rfl
        rwa [hEmb.injective hYeq]
      · by_cases hhi : t = t_hi
        · have hU_pt : (ρs, φs) ∈ Ioo r_in r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi) :=
            ⟨hρs, ⟨hφs.1, by linarith [hφs.2, Real.pi_pos]⟩⟩
          obtain ⟨m, _, hYm, hlm⟩ := hU_on_V _ hU_pt
          have hYeq : Y q = Y m := by rw [← hYqt, hYm, hhi]
          rwa [hEmb.injective hYeq]
        · have hqE : Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u :=
            ⟨(ρs, φs, t), ⟨hρs, hφs, lt_of_le_of_ne htIcc.1 (Ne.symm hlo),
              lt_of_le_of_ne htIcc.2 hhi⟩, hYqt⟩
          obtain ⟨r_loc, hr_pos, hG⟩ := hLoc.localGraph ρs ρs hρs.1 hρs.2
          have hnorm : ‖spatialGraphProjection 0 1 (Y q)‖ ∈ Icc ρs ρs := by
            rw [← hYqt, norm_spatialGraphProjection_otherHalfBandMap (hB.r_in_pos.trans hρs.1).le]
            exact ⟨le_rfl, le_rfl⟩
          obtain ⟨σ, hσ0, _, hσp⟩ := hG q hqV hqE hnorm
          have h1 := (hσp _ (mem_ball_self hr_pos)).2.2
          rwa [hσ0] at h1
    obtain ⟨O, hO_nhds, hO_inj⟩ := hloc_q
    obtain ⟨U₀, hU₀_sub, hU₀_open, hqU₀⟩ := mem_nhds_iff.mp hO_nhds
    refine ⟨U₀, hU₀_open, hqU₀, fun q' ⟨hq'U₀, _, t', _, hYq't'⟩ => ?_⟩
    exact mem_singleton_iff.mpr (hO_inj (hU₀_sub hq'U₀) (hU₀_sub hqU₀) (by
      change spatialGraphProjection 0 1 (Y q') = spatialGraphProjection 0 1 (Y q)
      rw [← hYq't', ← hYqt, spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap]))
  -- Compact discrete set `Ks` is finite!
  have hK_fin : Ks.Finite := by
    classical
    choose O hO_open hqO hO_iso using hK_iso
    have hcov : Ks ⊆ ⋃ q : Ks, O q.1 q.2 := fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqO q hq⟩
    obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun q : Ks => O q.1 q.2)
      (fun q => hO_open q.1 q.2) hcov
    have hsub : Ks ⊆ (F.image Subtype.val : Set M) := by
      intro q hq
      obtain ⟨q', hq'F, hqO'⟩ := mem_iUnion₂.mp (hF hq)
      have hqq' : q = q'.1 := mem_singleton_iff.mp (hO_iso q'.1 q'.2 ⟨hqO', hq⟩)
      rw [hqq']; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq'F)
    exact (F.image Subtype.val).finite_toSet.subset hsub
  -- Heights of interior hits in `E₁ ∩ Y '' V` over `xs` form a finite set `T_set ⊆ ℝ`.
  let T_set : Set ℝ :=
    {t : ℝ | t ∈ Ioo t_lo t_hi ∧ otherHalfBandMap (ρs, φs, t) ∈ Y '' V}
  have hT_fin : T_set.Finite := by
    have hsub : T_set ⊆ (fun q : M => Y q 2) '' Ks := by
      rintro t ⟨ht, m, hmV, hYm⟩
      refine ⟨m, ⟨subset_closure hmV, ⟨t, ⟨ht.1.le, ht.2.le⟩, hYm.symm⟩⟩, ?_⟩
      change Y m 2 = t
      rw [hYm]; rfl
    exact (hK_fin.image _).subset hsub
  let T_fin : Finset ℝ := hT_fin.toFinset
  let m : ℕ := T_fin.card
  let e_ord : Fin m ≃o T_fin := T_fin.orderIsoOfFin rfl
  -- For each `i : Fin m`, associate the component graph `g i` passing through height `e_ord (Fin.rev i)`.
  have hmem_EV : ∀ i : Fin m,
      otherHalfBandMap (ρs, φs, (e_ord (Fin.rev i)).1) ∈
        otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V := by
    intro i
    have ht : (e_ord (Fin.rev i)).1 ∈ T_set := hT_fin.mem_toFinset.mp (e_ord (Fin.rev i)).2
    exact ⟨⟨(ρs, φs, (e_ord (Fin.rev i)).1), ⟨hρs, hφs, ht.1.1, ht.1.2⟩, rfl⟩, ht.2⟩
  choose g hg_cont hg_bet hg_comp using fun i : Fin m =>
    hpartA (otherHalfBandMap (ρs, φs, (e_ord (Fin.rev i)).1)) (hmem_EV i)
  have hg_at_star : ∀ i : Fin m, g i (ρs, φs) = (e_ord (Fin.rev i)).1 := by
    intro i
    have hmem : otherHalfBandMap (ρs, φs, (e_ord (Fin.rev i)).1) ∈
        otherHalfStripGraph r_in r_out φ_a φ_b (g i) := by
      rw [← hg_comp i]; exact mem_connectedComponentIn (hmem_EV i)
    obtain ⟨x, hxS, hEq⟩ := hmem
    have hcoord1 : (x.1, x.2, g i x) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨hxS.1, hxS.2, (hg_bet i x hxS).1, (hg_bet i x hxS).2⟩
    have ht := hT_fin.mem_toFinset.mp (e_ord (Fin.rev i)).2
    have hcoord2 : (ρs, φs, (e_ord (Fin.rev i)).1) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨hρs, hφs, ht.1.1, ht.1.2⟩
    have hpx := hB.map_injOn hcoord1 hcoord2 hEq
    have h1 : x.1 = ρs := congrArg Prod.fst hpx
    have h2 : x.2 = φs := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpx
    have h3 : g i x = (e_ord (Fin.rev i)).1 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpx
    rw [show x = (ρs, φs) from Prod.ext h1 h2] at h3
    exact h3
  have hg_ordered : ∀ i j : Fin m, i < j →
      ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, g j x < g i x := by
    intro i j hij
    have hlt_star : g j (ρs, φs) < g i (ρs, φs) := by
      rw [hg_at_star i, hg_at_star j]
      exact e_ord.strictMono (Fin.rev_lt_rev.mpr hij)
    have hdisj : ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, g j x ≠ g i x := by
      intro x hxS hEqx
      let P_x := otherHalfBandMap (x.1, x.2, g j x)
      have hPx_j : P_x ∈ connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V)
          (otherHalfBandMap (ρs, φs, (e_ord (Fin.rev j)).1)) := by
        rw [hg_comp j]; exact ⟨x, hxS, rfl⟩
      have hPx_i : P_x ∈ connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V)
          (otherHalfBandMap (ρs, φs, (e_ord (Fin.rev i)).1)) := by
        rw [hg_comp i]; exact ⟨x, hxS, by dsimp [P_x]; rw [hEqx]⟩
      have hcomp_eq : otherHalfStripGraph r_in r_out φ_a φ_b (g j) =
          otherHalfStripGraph r_in r_out φ_a φ_b (g i) := by
        rw [← hg_comp j, ← hg_comp i]
        exact (connectedComponentIn_eq hPx_j).trans (connectedComponentIn_eq hPx_i).symm
      have hmem_i : otherHalfBandMap (ρs, φs, g j (ρs, φs)) ∈
          otherHalfStripGraph r_in r_out φ_a φ_b (g i) := by
        rw [← hcomp_eq]; exact ⟨(ρs, φs), hxs, rfl⟩
      obtain ⟨x', hx'S, hEq'⟩ := hmem_i
      have hpx := hB.map_injOn ⟨hx'S.1, hx'S.2, (hg_bet i x' hx'S).1, (hg_bet i x' hx'S).2⟩
        ⟨hρs, hφs, (hg_bet j _ hxs).1, (hg_bet j _ hxs).2⟩ hEq'
      have h1 : x'.1 = ρs := congrArg Prod.fst hpx
      have h2 : x'.2 = φs := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpx
      have hx'eq : x' = (ρs, φs) := Prod.ext h1 h2
      have hval : g i x' = g j (ρs, φs) := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpx
      rw [hx'eq] at hval; linarith
    rcases otherHalf_ordered_disjoint_graphs hB.radii hB.angles (hg_cont j) (hg_cont i) hdisj with h | h
    · exact h
    · linarith [h (ρs, φs) hxs]
  refine ⟨m, g, ⟨hB, hg_cont, hg_bet, hg_ordered⟩, ?_⟩
  ext P
  constructor
  · intro hP
    obtain ⟨gP, _, hgP_bet, hgP_comp⟩ := hpartA P hP
    let tP := gP (ρs, φs)
    have hPstar_mem : otherHalfBandMap (ρs, φs, tP) ∈
        connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) P := by
      rw [hgP_comp]; exact ⟨(ρs, φs), hxs, rfl⟩
    have hPstar_EV := connectedComponentIn_subset _ _ hPstar_mem
    have htP_mem : tP ∈ T_fin :=
      hT_fin.mem_toFinset.mpr ⟨hgP_bet (ρs, φs) hxs, hPstar_EV.2⟩
    let i : Fin m := Fin.rev (e_ord.symm ⟨tP, htP_mem⟩)
    have htP_eq : (e_ord (Fin.rev i)).1 = tP := by
      dsimp [i]; rw [Fin.rev_rev, OrderIso.apply_symm_apply]
    have hcomp_eq : connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ Y '' V) P =
        otherHalfStripGraph r_in r_out φ_a φ_b (g i) := by
      rw [← hg_comp i, htP_eq]
      exact (connectedComponentIn_eq hPstar_mem).symm ▸ rfl
    exact mem_iUnion.mpr ⟨i, hcomp_eq ▸ mem_connectedComponentIn hP⟩
  · intro hP
    obtain ⟨i, hPi⟩ := mem_iUnion.mp hP
    rw [← hg_comp i] at hPi
    exact connectedComponentIn_subset _ _ hPi

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.OtherHalfLocalHorizGraph.of_proportional
#print axioms TwoAxisHelicoid.otherHalf_propII13a_component_graph
#print axioms TwoAxisHelicoid.otherHalf_propII13a
