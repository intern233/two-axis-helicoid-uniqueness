import TwoAxisHelicoid.PaperEveryBoundedFullTurnGapFiberAtACapturedNonzeroOriginalCurvatureCoreHasOneTrueFiniteFiberRankIndependentOfTheRayRadiusAndStartingPhase
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem the_interior_original_material_hits_on_the_spatial_chord_between_two_ordered_framed_heights_inject_into_the_complete_original_height_fiber_in_either_direction
    {M:Type*}(X:M→E3)(B:E3→ₗ[ℝ](Fin 3→ℝ))(o x y:E3){r φ lo hi:ℝ}(order:lo<hi)
    (ends:(B (x-o)=otherHalfBandMap (r,φ,lo) ∧ B (y-o)=otherHalfBandMap (r,φ,hi)) ∨
      (B (x-o)=otherHalfBandMap (r,φ,hi) ∧ B (y-o)=otherHalfBandMap (r,φ,lo))):
    Nonempty ({t:unitInterval|0<t ∧ t<1 ∧ x+t.val • (y-x)∈range X} ↪
      {b:ℝ|lo<b ∧ b<hi ∧ ∃v:M,B (X v-o)=otherHalfBandMap (r,φ,b)}):=by
  let C:={t:unitInterval|0<t ∧ t<1 ∧ x+t.val • (y-x)∈range X}
  let F:={b:ℝ|lo<b ∧ b<hi ∧ ∃v:M,B (X v-o)=otherHalfBandMap (r,φ,b)}
  have mapIt(h₀ h₁:ℝ)(ord:(h₀=lo ∧ h₁=hi) ∨ (h₀=hi ∧ h₁=lo))
      (start:B (x-o)=otherHalfBandMap (r,φ,h₀))(finish:B (y-o)=otherHalfBandMap (r,φ,h₁)):Nonempty (C ↪ F):=by
    let h:=fun t:unitInterval=>h₀+t.val*(h₁-h₀)
    have value(t:C):h t.val∈F:=by
      have bot:0<t.val.val:=t.property.1
      have top:t.val.val<1:=t.property.2.1
      have limits:lo<h t.val ∧ h t.val<hi:=by
        rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · constructor <;> dsimp [h] <;> nlinarith only [mul_pos bot (sub_pos.mpr order),mul_pos (sub_pos.mpr top) (sub_pos.mpr order)]
        · constructor <;> dsimp [h] <;> nlinarith only [mul_pos bot (sub_pos.mpr order),mul_pos (sub_pos.mpr top) (sub_pos.mpr order)]
      obtain ⟨z,eq⟩:=t.property.2.2
      refine ⟨limits.1,limits.2,z,?_⟩
      have decomp:x+t.val.val • (y-x)-o=(x-o)+t.val.val • ((y-o)-(x-o)):=by module
      rw [eq,decomp,map_add,map_smul,B.map_sub (y-o) (x-o),start,finish]
      funext j
      fin_cases j <;> simp [otherHalfBandMap,h]
    have ne:h₁-h₀≠0:=by rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
    refine ⟨⟨fun t=>⟨h t.val,value t⟩,?_⟩⟩
    intro t u eq
    have eq':h t.val=h u.val:=congrArg (fun w:F=>w.val) eq
    apply Subtype.ext
    apply Subtype.ext
    exact mul_right_cancel₀ ne (add_left_cancel eq')
  rcases ends with ⟨s,e⟩|⟨s,e⟩
  · exact mapIt lo hi (Or.inl ⟨rfl,rfl⟩) s e
  · exact mapIt hi lo (Or.inr ⟨rfl,rfl⟩) s e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_interior_original_material_hits_on_the_spatial_chord_between_two_ordered_framed_heights_inject_into_the_complete_original_height_fiber_in_either_direction
