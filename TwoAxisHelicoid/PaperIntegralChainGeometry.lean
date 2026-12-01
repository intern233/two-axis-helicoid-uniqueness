import TwoAxisHelicoid.PaperIntegralPlaneHomology
import TwoAxisHelicoid.PaperSingularChainGeometry

/-! Actual singular chains with integer coefficients and their boundary maps. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev integralGeometricComplex (X : Type) [TopologicalSpace X] :=
  (geometricSingularSet X).chainComplex integralCoefficient

def integralSimplexChain {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+1)),X)) :
    (integralGeometricComplex X).X n :=
  (geometricSingularSet X).ιChainComplex (R:=integralCoefficient) (geometricSimplex σ) (1 : ℤ)

def integralVertexChain (x : X) : (integralGeometricComplex X).X 0 :=
  integralSimplexChain (ContinuousMap.const _ x)

theorem integralSimplexChain_boundary_one (σ : C(StdSimplex ℝ (Fin 2),X)) :
    (integralGeometricComplex X).d 1 0 (integralSimplexChain σ)=
      integralVertexChain (σ (.single 1))-integralVertexChain (σ (.single 0)) := by
  have h := congrArg (fun f : integralCoefficient ⟶ (integralGeometricComplex X).X 0 => f 1)
    ((geometricSingularSet X).ιChainComplex_d (R:=integralCoefficient) (geometricSimplex σ))
  rw [Fin.sum_univ_two] at h
  have face (i : Fin 2) : σ.comp (singularSimplexFace i)=
      ContinuousMap.const _ (σ (.single (i.succAbove 0))) := by
    rw [geometricSimplex_zero (σ.comp (singularSimplexFace i))]
    simp [singularSimplexFace,StdSimplex.map_single]
  change (integralGeometricComplex X).d 1 0 (integralSimplexChain σ)=
    (1 : ℤ) • integralSimplexChain (σ.comp (singularSimplexFace 0))+
    (-1 : ℤ) • integralSimplexChain (σ.comp (singularSimplexFace 1)) at h
  have hf0 : σ.comp (singularSimplexFace 0)=ContinuousMap.const _ (σ (.single 1)) := by
    simpa [Fin.succAbove] using face 0
  have hf1 : σ.comp (singularSimplexFace 1)=ContinuousMap.const _ (σ (.single 0)) := by
    simpa [Fin.succAbove] using face 1
  rw [hf0,hf1] at h
  simpa only [one_zsmul,neg_one_zsmul,integralVertexChain,sub_eq_add_neg] using h

theorem integralSimplexChain_boundary_two (σ : C(StdSimplex ℝ (Fin 3),X)) :
    (integralGeometricComplex X).d 2 1 (integralSimplexChain σ)=
      integralSimplexChain (σ.comp (singularSimplexFace 0))-
      integralSimplexChain (σ.comp (singularSimplexFace 1))+
      integralSimplexChain (σ.comp (singularSimplexFace 2)) := by
  have h := congrArg (fun f : integralCoefficient ⟶ (integralGeometricComplex X).X 1 => f 1)
    ((geometricSingularSet X).ιChainComplex_d (R:=integralCoefficient) (geometricSimplex σ))
  rw [Fin.sum_univ_three] at h
  change (integralGeometricComplex X).d 2 1 (integralSimplexChain σ)=
    (1 : ℤ) • integralSimplexChain (σ.comp (singularSimplexFace 0))+
    (-1 : ℤ) • integralSimplexChain (σ.comp (singularSimplexFace 1))+
    (1 : ℤ) • integralSimplexChain (σ.comp (singularSimplexFace 2)) at h
  simpa only [one_zsmul,neg_one_zsmul,sub_eq_add_neg] using h

def integralGeometricMap (f : C(X,Y)) : integralGeometricComplex X ⟶ integralGeometricComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient

theorem integralSimplexChain_map (f : C(X,Y)) {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n+1)),X)) :
    (integralGeometricMap f).f n (integralSimplexChain σ)=integralSimplexChain (f.comp σ) := by
  have h := congrArg (fun g : integralCoefficient ⟶ (integralGeometricComplex Y).X n => g 1)
    (SSet.ι_chainComplexMap_f (geometricSingularSet X) (geometricSingularSet Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient (geometricSimplex σ))
  exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralSimplexChain_boundary_one
#print axioms TwoAxisHelicoid.Paper.integralSimplexChain_boundary_two
#print axioms TwoAxisHelicoid.Paper.integralSimplexChain_map
