import TwoAxisHelicoid.PaperFiniteFamilyResolutionStep

/-! Iteration of physical crossing surgery on actual families of smooth
circles. The final family embeds jointly, preserving ordinary homology and
the spin corrected by the original count of transverse double values. -/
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

theorem finite_ordinary_spin_family_embedded_resolution [Fintype I] (u : I→RegularSpinCurve Y) (good : GoodOrdinarySpinFamily u) :
    ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y),
      (∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (w j).map)) ∧ IsEmbedding (spinFamilyMap w) ∧
      spinFamilyH1 w=spinFamilyH1 u ∧ spinFamilyValue E μ hμ w=correctedFamilySpin E μ hμ u := by
  classical
  let M {K : Type} (v : K→RegularSpinCurve Y) := spinCurveMultipleImage (spinFamilyMap v)
  suffices h : ∀ n (K : Type) [Fintype K] (v : K→RegularSpinCurve Y),GoodOrdinarySpinFamily v → (M v).ncard=n →
      ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y),
      (∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (w j).map)) ∧ IsEmbedding (spinFamilyMap w) ∧
      spinFamilyH1 w=spinFamilyH1 v ∧ spinFamilyValue E μ hμ w=correctedFamilySpin E μ hμ v by
    exact h _ I u good rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K _ v gv en
    by_cases nonempty : (M v).Nonempty
    · obtain ⟨p,hp⟩ := nonempty
      obtain ⟨J,inst,w,step⟩ := good_ordinary_spin_family_has_step E μ hμ v gv hp
      have ct : (M w).ncard+1=(M v).ncard := step.count
      have lt : (M w).ncard<n := by omega
      obtain ⟨L,instL,z,sz,emb,hz,vz⟩ := ih _ lt J w step.good rfl
      exact ⟨L,instL,z,sz,emb,hz.trans step.homology.symm,vz.trans step.spin.symm⟩
    · have mt : M v=∅ := Set.not_nonempty_iff_eq_empty.mp nonempty
      have inj : Function.Injective (spinFamilyMap v) := by
        intro a b eq
        by_contra ne
        exact nonempty ⟨spinFamilyMap v a,a,b,ne,rfl,eq.symm⟩
      refine ⟨K,inferInstance,v,gv.smooth,((spinFamilyMap v).continuous.isClosedEmbedding inj).isEmbedding,rfl,?_⟩
      change _=_ + ((M v).ncard:ZMod 2)
      simp [mt]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_ordinary_spin_family_embedded_resolution
