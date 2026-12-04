import TwoAxisHelicoid.PaperSpinStepCoordinates

/-! Resolve any double value of a finite family, irrespective of which two
parameter points have that value or of which components carry those points. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {I Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

theorem good_ordinary_spin_family_has_step [Fintype I] (u : I→RegularSpinCurve Y)
    (good : GoodOrdinarySpinFamily u) {p : Y} (hp : p∈spinCurveMultipleImage (spinFamilyMap u)) :
    ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y),OrdinarySpinFamilyStep E μ hμ u w := by
  classical
  obtain ⟨⟨i,a⟩,⟨j,b⟩,ne,ea,eb⟩ := hp
  have hit : (u i).map a=(u j).map b := ea.trans eb.symm
  by_cases ij : i=j
  · subst j
    let S := {k : I // k≠i}
    let e : Option S ≃ I := Equiv.optionSubtypeNe i
    let D : S→RegularSpinCurve Y := fun k=>u k.val
    have fam : spinFamilyOne D (u i)=u ∘ e := by funext k;cases k <;> rfl
    have g : GoodOrdinarySpinFamily (spinFamilyOne D (u i)) := fam ▸ good.reindex e
    have ab : a≠b := by intro h;subst b;exact ne rfl
    obtain ⟨v,w,step⟩ := unmarked_ordinary_spin_family_split E μ hμ D (u i) g ab hit
    refine ⟨Option (Option S),inferInstance,spinFamilyTwo D v w,step.transport_input E μ hμ ?_ ?_ ?_⟩
    · rw [fam];exact spinFamily_reindex_param u e
    · rw [fam];exact spinFamilyH1_reindex u e
    · rw [fam];exact spinFamilyValue_reindex E μ hμ u e
  · let S := {k : I // k≠i}
    let j' : S := ⟨j,Ne.symm ij⟩
    let T := {k : S // k≠j'}
    let e : Option (Option T) ≃ I := (Equiv.optionCongr (Equiv.optionSubtypeNe j')).trans (Equiv.optionSubtypeNe i)
    let D : T→RegularSpinCurve Y := fun k=>u k.val.val
    have fam : spinFamilyTwo D (u i) (u j)=u ∘ e := by funext k;rcases k with _|(_|k) <;> rfl
    have g : GoodOrdinarySpinFamily (spinFamilyTwo D (u i) (u j)) := fam ▸ good.reindex e
    obtain ⟨w,step⟩ := unmarked_ordinary_spin_family_join E μ hμ D (u i) (u j) g hit
    refine ⟨Option T,inferInstance,spinFamilyOne D w,step.transport_input E μ hμ ?_ ?_ ?_⟩
    · rw [fam];exact spinFamily_reindex_param u e
    · rw [fam];exact spinFamilyH1_reindex u e
    · rw [fam];exact spinFamilyValue_reindex E μ hμ u e

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.good_ordinary_spin_family_has_step
