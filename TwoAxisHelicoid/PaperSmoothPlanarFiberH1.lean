import TwoAxisHelicoid.PaperSmoothPlanarCircleH1
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology CategoryTheory AlgebraicTopology
open scoped Topology

theorem singular_mod_two_map_id (X : Type) [TopologicalSpace X] :
    geometricSingularH1Map (ContinuousMap.id X) = 𝟙 (geometricSingularH1 X) :=
  ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_id (TopCat.of X)

theorem singular_mod_two_map_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A,B)) (g : C(B,C)) :
    geometricSingularH1Map (g.comp f) = geometricSingularH1Map f ≫ geometricSingularH1Map g :=
  ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

/-- Contractible radial and base coordinates preserve the single geometric
generator of first homology. -/
theorem circle_times_contractible_h1_cyclic {A R : Type} [TopologicalSpace A] [TopologicalSpace R]
    [ContractibleSpace R] (e : A ≃ₜ OrientationCircle × R) :
    ∃ z : geometricSingularH1 A, ∀ c, ∃ a : ZMod 2, c = a • z := by
  obtain ⟨r,⟨K⟩⟩ := id_nullhomotopic R
  let π : C(A,OrientationCircle) := ⟨fun x => (e x).1,continuous_fst.comp e.continuous⟩
  let i : C(OrientationCircle,A) := ⟨fun x => e.symm (x,r),e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hom : ContinuousMap.Homotopy (ContinuousMap.id A) (i.comp π) := {
    toFun := fun z => e.symm ((e z.2).1,K (z.1,(e z.2).2))
    continuous_toFun := e.symm.continuous.comp ((continuous_fst.comp (e.continuous.comp continuous_snd)).prodMk
      (K.continuous.comp (continuous_fst.prodMk (continuous_snd.comp (e.continuous.comp continuous_snd)))))
    map_zero_left := fun x => by rw [K.apply_zero];exact e.symm_apply_apply x
    map_one_left := fun x => by rw [K.apply_one];rfl }
  have same : geometricSingularH1Map (ContinuousMap.id A) = geometricSingularH1Map (i.comp π) :=
    (show TopCat.Homotopy (TopCat.ofHom _) (TopCat.ofHom _) from hom).congr_homologyMap_singularChainComplexFunctor spinCoefficient 1
  rw [singular_mod_two_map_id,singular_mod_two_map_comp] at same
  refine ⟨geometricSingularH1Map i fundamentalCircleGenerator,fun c => ?_⟩
  obtain ⟨a,ha⟩ := fundamentalCircleGenerator_spans (geometricSingularH1Map π c)
  refine ⟨a,?_⟩
  have ev := congrArg (fun f : geometricSingularH1 A ⟶ geometricSingularH1 A => f c) same
  change c = geometricSingularH1Map i (geometricSingularH1Map π c) at ev
  rw [ha,map_smul] at ev
  exact ev

abbrev PuncturedComplexSpinFiber := ({0}ᶜ : Set ℂ)

def puncturedSpinFiberHomeomorph :
    PuncturedComplexSpinFiber ≃ₜ OrientationCircle × Set.Ioi (0:ℝ) :=
  (homeomorphUnitSphereProd ℂ).trans
    ((AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm.prodCongr (Homeomorph.refl _))

theorem punctured_spin_fiber_h1_cyclic :
    ∃ z : geometricSingularH1 PuncturedComplexSpinFiber, ∀ c, ∃ a : ZMod 2, c = a • z := by
  let _ : ContractibleSpace (Set.Ioi (0:ℝ)) :=
    (show Convex ℝ (Set.Ioi (0:ℝ)) from convex_Ioi _).contractibleSpace ⟨1,by norm_num⟩
  exact circle_times_contractible_h1_cyclic puncturedSpinFiberHomeomorph

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.punctured_spin_fiber_h1_cyclic
