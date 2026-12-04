import TwoAxisHelicoid.PaperOpenHalfspaceCompactSlices
import TwoAxisHelicoid.PaperTruncatedHalfspaceMinimum
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A conformal minimal immersion proper in an open halfspace which stays in
a slab parallel to its boundary attains its supremal height. The immersion
is allowed to accumulate arbitrarily on the boundary of the open halfspace. -/
theorem proper_open_halfspace_slab_height_attains_max {M:Type*} [TopologicalSpace M] [T2Space M]
    {X:M→E3} (cx:Continuous X) (p:M) (m:E3) (unit:‖m‖=1) (pos:∀ q,0<⟪X q,m⟫_ℝ)
    (proper:IsProperMap (({v:E3|0<⟪v,m⟫_ℝ}:Set E3).codRestrict X pos))
    (charts:∀ q:M,∃ c:ℂ→M,∃ z:ℂ,c z=q ∧ ContinuousAt c z ∧
      let Z:=X ∘ c
      HarmonicAt Z z ∧ (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫_ℝ=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (bounded:BddAbove (range (fun q=>⟪X q,m⟫_ℝ))) :
    ∃ q:M,∀ v:M,⟪X v,m⟫_ℝ≤⟪X q,m⟫_ℝ := by
  obtain ⟨B,hB⟩ := bounded
  have top (q:M) : ⟪X q,m⟫_ℝ ≤ B := hB (mem_range_self q)
  obtain ⟨O,align⟩ := exists_isometry_with_prescribed_third_coordinate m unit
  let u : E3 := EuclideanSpace.single (2:Fin 3) (B+1)
  let Y (q:M) := u - O (X q)
  have cy : Continuous Y := continuous_const.sub (O.continuous.comp cx)
  have yh (q:M) : Y q 2 = B+1-⟪X q,m⟫_ℝ := by simp [Y,u,align]
  let δ := ⟪X p,m⟫_ℝ/2
  have dp : 0<δ := half_pos (pos p)
  let H := B+1-δ
  have room : Y p 2 < H := by rw [yh]; dsimp [H,δ]; linarith [pos p]
  have positive (q:M) : 0<Y q 2 := by rw [yh]; linarith [top q]
  have away (q:M) : Y q≠0 := by intro e; have h:=positive q; rw [e] at h; exact h.false
  have shell (a:ℝ) (_:0<a) (b:ℝ) :
      IsCompact {q:M|Y q 2≤H ∧ a≤‖Y q‖ ∧ ‖Y q‖≤b} := by
    let K := closedBall (0:E3) (‖u‖+b)
    have comp := open_halfspace_compact_closed_slices m pos proper dp (K:=K) (isCompact_closedBall _ _)
    have chy : Continuous (fun q=>Y q 2) := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp cy
    apply comp.of_isClosed_subset ((isClosed_le chy continuous_const).inter
      ((isClosed_le continuous_const cy.norm).inter (isClosed_le cy.norm continuous_const)))
    rintro q ⟨h,_,radius⟩
    constructor
    · change Y q 2≤H at h
      rw [yh] at h
      change B+1-⟪X q,m⟫_ℝ≤B+1-δ at h
      linarith
    · apply mem_closedBall_zero_iff.mpr
      calc ‖X q‖ = ‖u - Y q‖ := by change ‖X q‖ = ‖u - (u - O (X q))‖; rw [sub_sub_cancel,O.norm_map]
           _ ≤ ‖u‖+‖Y q‖ := norm_sub_le _ _
           _ ≤ ‖u‖+b := add_le_add_right radius _
  obtain ⟨q,lo⟩ := truncated_proper_minimal_halfspace_height_attains_min cy p room away
    (fun q=>(positive q).le) shell (by
      intro q
      obtain ⟨c,z,cz,cc,harm,iso,inj⟩ := charts q
      refine ⟨c,z,cz,cc,?_⟩
      let W := O ∘ (X ∘ c)
      obtain ⟨hW,sW,iW⟩ := rotated_physical_harmonic_conformal_immersion O harm iso inj
      have d : fderiv ℝ (Y ∘ c) z = -fderiv ℝ W z := by
        have diff : DifferentiableAt ℝ W z := hW.1.differentiableAt two_ne_zero
        have der := (hasFDerivAt_const u z (𝕜:=ℝ)).sub diff.hasFDerivAt
        rw [show (Y ∘ c) = (fun _ : ℂ => u) - W from rfl]
        simpa only [zero_sub] using der.fderiv
      refine ⟨(harmonicAt_const u).sub hW,?_,?_⟩
      · rw [d]
        simpa only [neg_apply,inner_neg_left,inner_neg_right,neg_neg,norm_neg] using sW
      · rw [d]
        exact fun _ _ eq => iW (neg_injective eq))
  exact ⟨q,fun v=>by have h:=lo v; rw [yh,yh] at h; linarith⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_open_halfspace_slab_height_attains_max
