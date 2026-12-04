import TwoAxisHelicoid.PaperArbitraryEmbeddedMulticurveSpinSum
/-! The precise remaining bordism assertion for a genuine geometric
quadratic refinement: a unique quadratic function with the correct spin on
every embedded representative exists if and only if every null-homologous
embedded multicurve has total spin zero. Both directions concern actual
singular first homology, the actual intersection pairing and actual spin. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

def nullEmbeddedSpinVanishes : Prop := ∀ (J : Type) [Fintype J] (u : J→SpinEmbeddedCircle Y),
  spinEmbeddedFamilyApart u → spinEmbeddedTotalH1 u=0 → spinEmbeddedTotalValue E μ hμ u=0

def representsActualEmbeddedSpin (Q : geometricSingularH1 Y→ZMod 2) : Prop :=
  ∀ (J : Type) [Fintype J] (u : J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u → Q (spinEmbeddedTotalH1 u)=spinEmbeddedTotalValue E μ hμ u

include hμ in
theorem every_class_is_disjoint_embedded_sum (x : geometricSingularH1 Y) :
    ∃ (J : Type) (_ : Fintype J) (u : J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u ∧ spinEmbeddedTotalH1 u=x := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨J,inst,k,sk,emb,eq⟩ := surfaceSingularH1_embedded_spin_multicurve_representative E μ hμ x
  obtain ⟨u,au,uk⟩ := spin_pack_embedded_family k sk emb.injective
  have h1 : spinEmbeddedTotalH1 u=spinFamilyH1 k := Finset.sum_congr rfl
    (fun j _=>congrArg (fun a : RegularSpinCurve Y=>geometricCircleHomologyClass a.map) (uk j))
  exact ⟨J,inst,u,au,h1.trans eq⟩

theorem geometric_spin_descent_iff_null_embedded_spin (gen : spinEmbeddedCirclesGenerate Y) :
    (∃! Q : geometricSingularH1 Y→ZMod 2,representsActualEmbeddedSpin E μ hμ Q ∧
      ∀ x y,Q (x+y)=Q x+Q y+spinSurfaceIntersection gen x y) ↔ nullEmbeddedSpinVanishes E μ hμ := by
  classical
  constructor
  · rintro ⟨Q,⟨rep,quad⟩,_⟩ J inst u au null
    have q0 := quad 0 0
    simp only [map_zero,add_zero] at q0
    have zero : Q 0=0 := by
      rw [ZModModule.add_self] at q0
      exact q0
    exact (rep J u au).symm.trans (null ▸ zero)
  · intro van
    have same {I J : Type} [Fintype I] [Fintype J] (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y)
        (au : spinEmbeddedFamilyApart u) (av : spinEmbeddedFamilyApart v) (eq : spinEmbeddedTotalH1 u=spinEmbeddedTotalH1 v) :
        spinEmbeddedTotalValue E μ hμ u=spinEmbeddedTotalValue E μ hμ v := by
      obtain ⟨T,inst,w,aw,hw,pw⟩ := arbitrary_embedded_multicurve_spin_sum E μ hμ gen u v au av
      rw [eq,ZModModule.add_self] at hw
      rw [eq,spinSurfaceIntersection_alternating,add_zero,van T w aw hw] at pw
      have e := congrArg (fun k : ZMod 2=>k+spinEmbeddedTotalValue E μ hμ v) pw
      simpa only [zero_add,add_assoc,ZModModule.add_self,add_zero] using e.symm
    choose T inst k apart cls using every_class_is_disjoint_embedded_sum E μ hμ
    let Q := fun x=>let _ := inst x;spinEmbeddedTotalValue E μ hμ (k x)
    have eval (x : geometricSingularH1 Y) : Q x=spinEmbeddedTotalValue E μ hμ (k x) := rfl
    have rep : representsActualEmbeddedSpin E μ hμ Q := by
      intro J _ u au
      rw [eval]
      exact same _ u (apart _) au (cls _)
    refine ⟨Q,⟨rep,fun x y=>?_⟩,fun P hp=>funext (fun x=>?_)⟩
    · obtain ⟨J,instJ,w,aw,hw,pw⟩ := arbitrary_embedded_multicurve_spin_sum E μ hμ gen (k x) (k y) (apart x) (apart y)
      rw [cls x,cls y] at hw pw
      exact (hw ▸ rep J w aw).trans pw
    · exact (cls x ▸ hp.1 (T x) (k x) (apart x)).trans (eval x).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometric_spin_descent_iff_null_embedded_spin
