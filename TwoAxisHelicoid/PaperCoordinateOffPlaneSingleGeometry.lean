import TwoAxisHelicoid.TwoAxisBranch2HalfspaceRigidity
import TwoAxisHelicoid.PaperOriginalIsolatedBlowdownNonflatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper.OffPlaneGeometry
open TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Off-plane part of the two-axis symmetry argument, with only the local geometry imports it uses. -/
theorem isolated_origin_flat_plane_excludes_off_plane_double_points
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (hiso : S ⊆ {(0 : E3)})
    (hno_x2 : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} (hflat0 : IsFlatBlowdownPlane A n₀ 0) :
    (∀ y ∈ L, ⟪y, n₀⟫ ≠ 0 → ¬HasDoubleNormalSheets s N a l S L y) ∧
    (∀ x ∈ L, 0 < ⟪x, n₀⟫ →
      closure (A.leaf x) ∩ {z : E3 | 0 < ⟪z, n₀⟫} = A.leaf x ∩ {z : E3 | 0 < ⟪z, n₀⟫}) ∧
    (∀ x ∈ L, ⟪x, n₀⟫ < 0 →
      closure (A.leaf x) ∩ {z : E3 | ⟪z, n₀⟫ < 0} = A.leaf x ∩ {z : E3 | ⟪z, n₀⟫ < 0}) ∧
    (∃ x ∈ L \ S, ⟪x, n₀⟫ ≠ 0 ∧ ¬HasDoubleNormalSheets s N a l S L x ∧
      ¬∃ m : E3, ‖m‖ = 1 ∧ ∀ z ∈ A.leaf x, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, m⟫ = 0) := by
  have hn₀_norm : ‖n₀‖ = 1 := hflat0.1
  have hno_double : ∀ y ∈ L, ⟪y, n₀⟫ ≠ 0 → ¬HasDoubleNormalSheets s N a l S L y := by
    intro y hyL hy_ne hdouble
    have hy_notS : y ∉ S := fun hyS => by
      have hy0 : y = 0 := hiso hyS
      rw [hy0, inner_zero_left] at hy_ne
      exact hy_ne rfl
    have hy_reg : y ∈ L \ S := ⟨hyL, hy_notS⟩
    have h0_absent : (0 : E3) ∉ A.leaf y := fun h0 => by
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · have hflat_neg := flat_plane_neg_normal A hflat0
        rw [neg_zero] at hflat_neg
        have hpos := leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hflat_neg hy_reg
          (by rw [inner_neg_right]; linarith) 0 h0
        rw [inner_zero_left] at hpos; exact lt_irrefl _ hpos
      · have hpos := leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hflat0 hy_reg hgt 0 h0
        rw [inner_zero_left] at hpos; exact lt_irrefl _ hpos
    have honly : closure (A.leaf y) ∩ S ⊆ {(0 : E3)} := fun w hw => hiso hw.2
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · have hflat_neg := flat_plane_neg_normal A hflat0
      rw [neg_zero] at hflat_neg
      have hside : ∀ w ∈ A.leaf y, 0 ≤ ⟪w - (0 : E3), -n₀⟫ := fun w hw => by
        rw [sub_zero]
        exact (leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hflat_neg hy_reg
          (by rw [inner_neg_right]; linarith) w hw).le
      obtain ⟨_, _, hflat_y⟩ :=
        double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hy_reg hdouble h0_absent honly
          (by rw [norm_neg]; exact hn₀_norm) hside
      obtain ⟨z, hzS, hzP⟩ :=
        flat_blowdown_plane_meets_S cm cm2 s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hno_x2 hflat_y
      have hz0 : z = 0 := hiso hzS
      have hzP' : ⟪z, -n₀⟫ = ⟪y, -n₀⟫ := hzP
      rw [hz0, inner_zero_left, inner_neg_right] at hzP'
      linarith
    · have hside : ∀ w ∈ A.leaf y, 0 ≤ ⟪w - (0 : E3), n₀⟫ := fun w hw => by
        rw [sub_zero]
        exact (leaf_stays_strictly_above_flat_plane cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hflat0 hy_reg hgt w hw).le
      obtain ⟨_, _, hflat_y⟩ :=
        double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hy_reg hdouble h0_absent honly
          hn₀_norm hside
      obtain ⟨z, hzS, hzP⟩ :=
        flat_blowdown_plane_meets_S cm cm2 s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hno_x2 hflat_y
      have hz0 : z = 0 := hiso hzS
      have hzP' : ⟪z, n₀⟫ = ⟪y, n₀⟫ := hzP
      rw [hz0, inner_zero_left] at hzP'
      linarith
  have hcont_in : Continuous (fun z : E3 => ⟪z, n₀⟫) := continuous_id.inner continuous_const
  obtain ⟨x_nf, hx_nf_reg, hnf⟩ :=
    raw_isolated_origin_blowdown_has_nonflat_leaf s horizontal vertical a shrinks hfiner A hiso regular outside
  have hx_nf_off : ⟪x_nf, n₀⟫ ≠ 0 := fun hx0 =>
    hnf ⟨n₀, hn₀_norm, hflat0.2.2.2 x_nf hx_nf_reg hx0⟩
  refine ⟨hno_double, ?_, ?_, ⟨x_nf, hx_nf_reg, hx_nf_off, hno_double x_nf hx_nf_reg.1 hx_nf_off, hnf⟩⟩
  · intro x hxL hx_pos
    exact single_sheet_leaf_closed_in_regular_open_set hfiner A regular hits outside
      hN_cont hN_unit hN_perp (isOpen_lt continuous_const hcont_in)
      (fun y hy hyS => by
        have h0 : y = 0 := hiso hyS; change 0 < ⟪y, n₀⟫ at hy
        rw [h0, inner_zero_left] at hy; exact lt_irrefl _ hy)
      (fun y ⟨hyL, hy_pos⟩ => hno_double y hyL (ne_of_gt hy_pos)) ⟨hxL, hx_pos⟩
  · intro x hxL hx_neg
    exact single_sheet_leaf_closed_in_regular_open_set hfiner A regular hits outside
      hN_cont hN_unit hN_perp (isOpen_lt hcont_in continuous_const)
      (fun y hy hyS => by
        have h0 : y = 0 := hiso hyS; change ⟪y, n₀⟫ < 0 at hy
        rw [h0, inner_zero_left] at hy; exact lt_irrefl _ hy)
      (fun y ⟨hyL, hy_neg⟩ => hno_double y hyL (ne_of_lt hy_neg)) ⟨hxL, hx_neg⟩

end TwoAxisHelicoid.Paper.OffPlaneGeometry
#print axioms TwoAxisHelicoid.Paper.OffPlaneGeometry.isolated_origin_flat_plane_excludes_off_plane_double_points
