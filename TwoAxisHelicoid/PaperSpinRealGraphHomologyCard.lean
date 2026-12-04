import TwoAxisHelicoid.PaperSpinRealGraphLoopSpan
import Mathlib.FieldTheory.Finiteness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function CategoryTheory
open scoped Topology
namespace SpinTwoRealLines
variable {X:Type} [TopologicalSpace X] [T2Space X] (G:SpinTwoRealLines X)
theorem singular_homology_card {o:ℝ} (mem:o∈G.vertices) :
    Finite (geometricSingularH1 X) ∧ Nat.card (geometricSingularH1 X)≤2^(G.vertices.card-1) := by
  classical
  let _:=G.path_connected mem
  let R:=ZMod 2
  let W:=G.generatorSpan o
  let gen:=fun e : ↥(G.vertices.erase o)=>G.potential o false (e:ℝ)-G.potential o true (e:ℝ)
  let ι:=(geometricSingularComplex X).homologyι 1
  have im (c:geometricSingularH1 X) : ι c∈W := by
    obtain ⟨p,hp⟩:=geometricSingularH1_representedByLoop (G.sheet false o) c
    rw [←hp];change (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass p)∈W
    rw [generalLoopClass_opcycles]
    exact G.loop_in_span o p
  let f:=fun c:geometricSingularH1 X=>(⟨ι c,im c⟩:W)
  have inj : Injective f := fun _ _ h=>(ModuleCat.mono_iff_injective ι).mp inferInstance (congrArg Subtype.val h)
  let _ : Module.Finite (ZMod 2) W := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range gen)
  let _ : Finite W := Module.finite_of_finite (ZMod 2)
  refine ⟨Finite.of_injective f inj,(Nat.card_le_card_of_injective f inj).trans ?_⟩
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_eq_fintype_card,ZMod.card]
  apply Nat.pow_le_pow_right (by decide)
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (range gen))≤_
  have upper:=finrank_span_le_card (R:=ZMod 2) (range gen)
  have size:=Fintype.card_range_le gen
  rw [←Set.toFinset_card] at size
  refine upper.trans (size.trans ?_)
  simp [Finset.card_erase_of_mem mem]

end SpinTwoRealLines
namespace SpinOddBranchModel
variable (B:SpinOddBranchModel)
theorem real_compact_singular_homology_card_bound (rs:∀ e∈B.S,e.im=0) :
    Nat.card (geometricSingularH1 B.Curve) ≤ 2^(2*B.g) := by
  classical
  let G:=spinRealBranchLines rs
  have inj : Set.InjOn Complex.re (B.S:Set ℂ) := fun x hx y hy h=>Complex.ext h ((rs x hx).trans (rs y hy).symm)
  have count : G.vertices.card=2*B.g+1 := (Finset.card_image_of_injOn inj).trans B.size
  obtain ⟨o,mem⟩:=Finset.card_pos.mp (by omega : 0<G.vertices.card)
  obtain ⟨fin,upper⟩:=G.singular_homology_card mem
  have proj:=Nat.card_le_card_of_surjective _ (B.real_graph_inclusion_homology_surjective rs)
  exact proj.trans (by simpa [count] using upper)

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.real_compact_singular_homology_card_bound
