import TwoAxisHelicoid.PaperUniqueGeometricIntersectionForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Finiteness and support of actual mod-two singular chains. Every chain
has a finite simplex expansion, and the chain map of an injection is
injective in each degree. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial BigOperators
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev spinSimplex (X : Type) [TopologicalSpace X] (n : ℕ) := C(StdSimplex ℝ (Fin (n+1)),X)

theorem spin_singular_simplex_expansion {n : ℕ} (v : (geometricSingularComplex X).X n) :
    ∃ c : spinSimplex X n →₀ ZMod 2,(c.sum fun σ a=>a • geometricSimplexChain σ)=v := by
  let M := (geometricSingularComplex X).X n
  let V : Submodule (ZMod 2) M := Submodule.span (ZMod 2) (range (geometricSimplexChain (n:=n) (X:=X)))
  have zero : ModuleCat.ofHom V.mkQ=0 := by
    apply SSet.chainComplex_hom_ext
    intro x
    let σ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)) x
    have eq : x=geometricSimplex σ := (Equiv.symm_apply_apply _ _).symm
    rw [eq]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change V.mkQ (geometricSimplexChain σ)=0
    exact (Submodule.Quotient.mk_eq_zero V).mpr (Submodule.subset_span (mem_range_self _))
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  apply (Submodule.Quotient.mk_eq_zero V).mp
  exact congrArg (fun h : M ⟶ ModuleCat.of (ZMod 2) (M ⧸ V)=>h v) zero

def spinSingularSimplexEvaluation {n : ℕ} {A : Type} [AddCommGroup A] [Module (ZMod 2) A]
    (v : spinSimplex X n→A) : (geometricSingularComplex X).X n ⟶ ModuleCat.of (ZMod 2) A :=
  Sigma.desc (fun σ=>ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (v ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)) σ))))

theorem spinSingularSimplexEvaluation_apply {n : ℕ} {A : Type} [AddCommGroup A] [Module (ZMod 2) A]
    (v : spinSimplex X n→A) (σ : spinSimplex X n) : spinSingularSimplexEvaluation v (geometricSimplexChain σ)=v σ := by
  have eq : (geometricSingularSet X).ιChainComplex (geometricSimplex σ) ≫ spinSingularSimplexEvaluation v=
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (v σ)) := by
    simp only [spinSingularSimplexEvaluation,SSet.ιChainComplex,colimit.ι_desc]
    change ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (v (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌))
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ)))))=_
    rw [Equiv.apply_symm_apply]
  have atOne := congrArg (fun f : spinCoefficient ⟶ ModuleCat.of (ZMod 2) A=>f 1) eq
  change spinSingularSimplexEvaluation v (geometricSimplexChain σ)=(1:ZMod 2) • v σ at atOne
  simpa only [one_smul] using atOne

theorem geometric_singular_chain_map_injective (f : C(X,Y)) (inj : Function.Injective f) (n : ℕ) :
    Function.Injective ((geometricSingularMap f).f n) := by
  classical
  let M := (geometricSingularComplex X).X n
  let A : spinSimplex X n→spinSimplex Y n := fun σ=>f.comp σ
  have ia : Function.Injective A := by
    intro σ τ eq
    ext1 p
    exact inj (DFunLike.congr_fun eq p)
  let back : spinSimplex Y n→M := fun τ=>if h : τ∈range A then geometricSimplexChain h.choose else 0
  let L := spinSingularSimplexEvaluation back
  have inv (σ : spinSimplex X n) : L ((geometricSingularMap f).f n (geometricSimplexChain σ))=geometricSimplexChain σ := by
    rw [geometricSimplexChain_map,spinSingularSimplexEvaluation_apply]
    have m : A σ∈range A := mem_range_self _
    change (if h : A σ∈range A then geometricSimplexChain h.choose else 0)=_
    rw [dite_eq_left m,ia m.choose_spec]
  have comp : (geometricSingularMap f).f n ≫ L=𝟙 M := by
    apply SSet.chainComplex_hom_ext
    intro x
    let σ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)) x
    have eq : x=geometricSimplex σ := (Equiv.symm_apply_apply _ _).symm
    rw [eq]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact inv σ
  exact Function.LeftInverse.injective (g:=L) (f:=((geometricSingularMap f).f n)) (fun v=>ConcreteCategory.congr_hom comp v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometric_singular_chain_map_injective
#print axioms TwoAxisHelicoid.Paper.spin_singular_simplex_expansion
