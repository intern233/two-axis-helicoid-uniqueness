import TwoAxisHelicoid.PaperPlaneSingularHomology
import TwoAxisHelicoid.PaperLoopSingularClass

/-! Explicit continuous simplices as elements of the actual singular chain
complex, with the degree-one and degree-two boundary formulas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev geometricSingularSet (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev geometricSingularComplex (X : Type) [TopologicalSpace X] :=
  (geometricSingularSet X).chainComplex spinCoefficient

def geometricSimplex {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+1)),X)) :
    (geometricSingularSet X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ

def geometricSimplexChain {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+1)),X)) :
    (geometricSingularComplex X).X n :=
  (geometricSingularSet X).ιChainComplex (R:=spinCoefficient) (geometricSimplex σ) (1 : ZMod 2)

theorem geometricSimplex_face {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+2)),X)) (i : Fin (n+2)) :
    (geometricSingularSet X).δ i (geometricSimplex σ)=
      geometricSimplex (σ.comp (singularSimplexFace i)) := rfl

def singularVertexChain (x : X) : (geometricSingularComplex X).X 0 :=
  geometricSimplexChain (ContinuousMap.const _ x)

theorem geometricSimplex_zero (σ : C(StdSimplex ℝ (Fin 1),X)) :
    σ=ContinuousMap.const _ (σ (.single 0)) := by
  ext t
  have ht : t=StdSimplex.single 0 := Subsingleton.elim _ _
  rw [ht]
  rfl

theorem geometricSimplexChain_boundary_one (σ : C(StdSimplex ℝ (Fin 2),X)) :
    (geometricSingularComplex X).d 1 0 (geometricSimplexChain σ)=
      singularVertexChain (σ (.single 1))-singularVertexChain (σ (.single 0)) := by
  have h := congrArg (fun f : spinCoefficient ⟶ (geometricSingularComplex X).X 0 => f 1)
    ((geometricSingularSet X).ιChainComplex_d (R:=spinCoefficient) (geometricSimplex σ))
  rw [Fin.sum_univ_two] at h
  have face (i : Fin 2) : σ.comp (singularSimplexFace i)=
      ContinuousMap.const _ (σ (.single (i.succAbove 0))) := by
    rw [geometricSimplex_zero (σ.comp (singularSimplexFace i))]
    simp [singularSimplexFace,StdSimplex.map_single]
  change (geometricSingularComplex X).d 1 0 (geometricSimplexChain σ)=
    (1 : ℤ) • geometricSimplexChain (σ.comp (singularSimplexFace 0))+
    (-1 : ℤ) • geometricSimplexChain (σ.comp (singularSimplexFace 1)) at h
  have hf0 : σ.comp (singularSimplexFace 0)=ContinuousMap.const _ (σ (.single 1)) := by
    simpa [Fin.succAbove] using face 0
  have hf1 : σ.comp (singularSimplexFace 1)=ContinuousMap.const _ (σ (.single 0)) := by
    simpa [Fin.succAbove] using face 1
  rw [hf0,hf1] at h
  simpa only [one_zsmul,neg_one_zsmul,singularVertexChain,sub_eq_add_neg] using h

theorem geometricSimplexChain_boundary_two (σ : C(StdSimplex ℝ (Fin 3),X)) :
    (geometricSingularComplex X).d 2 1 (geometricSimplexChain σ)=
      geometricSimplexChain (σ.comp (singularSimplexFace 0))-
      geometricSimplexChain (σ.comp (singularSimplexFace 1))+
      geometricSimplexChain (σ.comp (singularSimplexFace 2)) := by
  have h := congrArg (fun f : spinCoefficient ⟶ (geometricSingularComplex X).X 1 => f 1)
    ((geometricSingularSet X).ιChainComplex_d (R:=spinCoefficient) (geometricSimplex σ))
  rw [Fin.sum_univ_three] at h
  change (geometricSingularComplex X).d 2 1 (geometricSimplexChain σ)=
    (1 : ℤ) • geometricSimplexChain (σ.comp (singularSimplexFace 0))+
    (-1 : ℤ) • geometricSimplexChain (σ.comp (singularSimplexFace 1))+
    (1 : ℤ) • geometricSimplexChain (σ.comp (singularSimplexFace 2)) at h
  simpa only [one_zsmul,neg_one_zsmul,sub_eq_add_neg] using h

def geometricSingularMap (f : C(X,Y)) : geometricSingularComplex X ⟶ geometricSingularComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) spinCoefficient

theorem geometricSimplexChain_map (f : C(X,Y)) {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n+1)),X)) :
    (geometricSingularMap f).f n (geometricSimplexChain σ)=geometricSimplexChain (f.comp σ) := by
  have h := congrArg (fun g : spinCoefficient ⟶ (geometricSingularComplex Y).X n => g 1)
    (SSet.ι_chainComplexMap_f (geometricSingularSet X) (geometricSingularSet Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) spinCoefficient (geometricSimplex σ))
  exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometricSimplexChain_boundary_one
#print axioms TwoAxisHelicoid.Paper.geometricSimplexChain_boundary_two
#print axioms TwoAxisHelicoid.Paper.geometricSimplexChain_map
