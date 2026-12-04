import TwoAxisHelicoid.PaperSpinRealizedSaddleCycles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_finite_family_character_and_count {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y):
    spinEmbeddedTotalValue E μ sq u=surfaceTangentSpinCharacter E μ sq (∑j,(u j).curve.tangentClass)+(Fintype.card J:ZMod 2) :=by
  simp only [spinEmbeddedTotalValue,RegularSpinCurve.spin_eq_character,Finset.sum_add_distrib,map_sum,Finset.sum_const,Finset.card_univ,nsmul_one]

theorem spin_saddle_tangent_and_count_cancel {J K:Type} [Fintype J] [Fintype K] (u:J→SpinEmbeddedCircle Y) (v:K→SpinEmbeddedCircle Y)
    (d:geometricSingularH1 (SurfaceNonzeroTangent Y)) (odd:surfaceTangentSpinCharacter E μ sq d=1)
    (sign:let X:=∑j,(u j).curve.tangentClass
          let Y':=∑k,(v k).curve.tangentClass
          let ι:=(geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1
          ι X-ι Y'=ι d ∨ ι Y'-ι X=ι d) (cards:(Fintype.card J:ZMod 2)+(Fintype.card K:ZMod 2)=1):
    spinEmbeddedTotalValue E μ sq u=spinEmbeddedTotalValue E μ sq v :=by
  let X:=∑j,(u j).curve.tangentClass
  let Y':=∑k,(v k).curve.tangentClass
  let χ:=surfaceTangentSpinCharacter E μ sq
  let ι:=(geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1
  have inj:Injective ι:=(ModuleCat.mono_iff_injective ι).mp inferInstance
  have comm {x y:geometricSingularH1 (SurfaceNonzeroTangent Y)} (h:ι x-ι y=ι d):χ x-χ y=1:=by
    have eq:x-y=d:=by apply inj;rw [map_sub];exact h
    rw [←map_sub,eq];exact odd
  rw [spin_finite_family_character_and_count,spin_finite_family_character_and_count]
  have algebra:∀x y c b:ZMod 2,(x-y=1 ∨ y-x=1)→c+b=1→x+c=y+b:=by decide
  exact algebra (χ X) (χ Y') _ _ (sign.imp comm comm) cards

theorem spin_untouched_has_realized_value {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y) (j:Bool→J) (ap:spinEmbeddedFamilyApart u):
    ∃z:ZMod 2,spinRealizedOn E μ sq (spinUntouchedSupport u j) z :=by
  classical
  let K:Type:={k:J // k≠j false ∧ k≠j true}
  let v (k:K):=u k.val
  exact ⟨_,K,inferInstance,v,fun k l ne=>ap (fun eq=>ne (Subtype.ext eq)),rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_tangent_and_count_cancel
