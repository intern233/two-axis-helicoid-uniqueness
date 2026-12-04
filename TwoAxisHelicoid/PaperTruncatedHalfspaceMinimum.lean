import TwoAxisHelicoid.PaperPuncturedHalfspaceHeightMinimum
import TwoAxisHelicoid.PaperProperExhaustionMinimum
import TwoAxisHelicoid.PaperPuncturedHalfspaceLocalComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology InnerProductSpace Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- The upper part of a surface may have noncompact radial shells. To attain
a minimum it suffices that the closed sublevel below one height containing an
interior point has compact radial shells. -/
theorem truncated_proper_minimal_halfspace_height_attains_min {M:Type*}
    [TopologicalSpace M] [T2Space M] {X:M→E3} (cx:Continuous X) (p:M) {H:ℝ}
    (room : X p 2 < H) (away:∀ q,X q≠0) (positive:∀ q,0≤X q 2)
    (shell:∀ a>0,∀ b:ℝ,IsCompact {q| X q 2 ≤ H ∧ a≤‖X q‖ ∧ ‖X q‖≤b})
    (charts:∀ q:M,∃ c:ℂ→M,∃ z:ℂ,c z=q ∧ ContinuousAt c z ∧
      let Y:=X ∘ c
      HarmonicAt Y z ∧ (⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z)):
    ∃ q:M,∀ w:M,X q 2≤X w 2:=by
  let a:=min 1 ‖X p‖
  let b:=max ‖X p‖ (Real.exp (2*H^2+1)+H^2+2)
  let K:={q:M|X q 2 ≤ H ∧ a≤‖X q‖ ∧ ‖X q‖≤b}
  have ap:0<a:=lt_min zero_lt_one (norm_pos_iff.mpr (away p))
  have pk:p∈K:=⟨room.le,min_le_right _ _,le_max_left _ _⟩
  have ch:Continuous (fun q=>X q 2):=(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp cx
  obtain ⟨q,_,best⟩:=minimum_on_compact_core_of_weak_superharmonic_exhaustion (h:=fun q=>X q 2)
    (B:=puncturedHalfspaceExhaustion ∘ X) (T:=fun q=>‖X q‖^2) ch (halfspace_exhaustion_continuous_off_zero cx away)
    (cx.norm.pow 2) (fun q=>halfspace_exhaustion_nonnegative _) (fun q=>sq_nonneg _) (K:=K) (shell a ap b) ⟨p,pk⟩
    (H:=H) ⟨p,pk,room⟩
    (by
      intro ε ep b hb
      let W := {q:M | X q 2 ≤ H}
      let X' : W → E3 := fun q => X q.1
      have trunc : ∀ a>0,∀ b:ℝ,IsCompact {q:W | a ≤ ‖X' q‖ ∧ ‖X' q‖≤b} := by
        intro lo lp hi
        apply IsEmbedding.subtypeVal.isCompact_iff.mpr
        have eq : Subtype.val '' {q:W | lo≤‖X' q‖ ∧ ‖X' q‖≤hi} =
            {q:M | X q 2≤H ∧ lo≤‖X q‖ ∧ ‖X q‖≤hi} := by
          ext q
          constructor
          · rintro ⟨v,h,rfl⟩
            exact ⟨v.property,h⟩
          · rintro ⟨h,hlo,hhi⟩
            exact ⟨⟨q,h⟩,⟨hlo,hhi⟩,rfl⟩
        rw [eq]
        exact shell lo lp hi
      have compact := punctured_halfspace_perturbed_height_sublevel_compact
        (X:=X') (cx.comp continuous_subtype_val) (fun q=>away q.1) (fun q=>positive q.1) trunc (H:=b) ep
      convert compact.image continuous_subtype_val using 1
      ext q
      constructor
      · intro h
        change X q 2 + ε * puncturedHalfspaceExhaustion (X q) ≤ b at h
        have cond : X q 2≤H := by linarith [mul_nonneg ep.le (halfspace_exhaustion_nonnegative (X q))]
        exact ⟨⟨q,cond⟩,h,rfl⟩
      · rintro ⟨v,h,rfl⟩
        exact h)
    (by
      intro q qK qH ε ep δ dp mn
      obtain ⟨c,z,cz,cc,harm,iso,inj⟩:=charts q
      let Y:=X ∘ c
      have cTo:Tendsto c (𝓝 z) (𝓝 q):=cz ▸ cc
      have pull:IsLocalMin (fun w=>Y w 2+ε*puncturedHalfspaceExhaustion (Y w)-δ*‖Y w‖^2) z:=by
        filter_upwards [cTo.eventually mn] with w hw
        change X (c z) 2+ε*puncturedHalfspaceExhaustion (X (c z))-δ*‖X (c z)‖^2≤_
        rw [cz]
        exact hw
      apply punctured_halfspace_local_minimum_impossible harm iso inj (away (c z)) _ ep dp pull
      rcases halfspace_exhaustion_local_branches cx (min_le_left _ _) (le_max_right _ _) (positive q) qH (fun h=>qK ⟨qH.le,h⟩) with small|⟨large,far⟩
      · exact Or.inl (small.comp_tendsto cTo)
      · exact Or.inr ⟨by simpa only [Y,Function.comp_apply,cz] using large,far.comp_tendsto cTo⟩)
  exact ⟨q,best⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.truncated_proper_minimal_halfspace_height_attains_min
