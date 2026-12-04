import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import Mathlib.Topology.Homotopy.Product
noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology CategoryTheory
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def spinProductLeft (y : Y) : C(X,X × Y) := ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩
def spinProductRight (x : X) : C(Y,X × Y) := ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

theorem spin_product_loop_class {x : X} {y : Y} (p : Path x x) (q : Path y y) :
    geometricLoopHomologyClass (p.prod q) =
      geometricSingularH1Map (spinProductLeft y) (geometricLoopHomologyClass p) +
      geometricSingularH1Map (spinProductRight x) (geometricLoopHomologyClass q) := by
  rw [geometricLoopHomologyClass_map,geometricLoopHomologyClass_map]
  change geometricLoopHomologyClass (p.prod q) = geometricLoopHomologyClass (p.prod (Path.refl y)) +
    geometricLoopHomologyClass ((Path.refl x).prod q)
  rw [←generalLoopClass_trans (p.prod (Path.refl y)) ((Path.refl x).prod q)]
  have homo : ((p.prod (Path.refl y)).trans ((Path.refl x).prod q)).Homotopic (p.prod q) := by
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl p) (Path.Homotopy.reflTrans q)⟩
  exact generalLoopClass_homotopic homo.symm

/-- Actual mod-two first singular homology of a product splits into its
base and fiber classes. The splitting uses the actual two slice maps and
the two projections, with any chosen base point. -/
theorem geometric_H1_product_slices [PathConnectedSpace X] [PathConnectedSpace Y]
    (x : X) (y : Y) (c : geometricSingularH1 (X × Y)) :
    c = geometricSingularH1Map (spinProductLeft y) (geometricSingularH1Map (ContinuousMap.fst : C(X × Y,X)) c) +
        geometricSingularH1Map (spinProductRight x) (geometricSingularH1Map (ContinuousMap.snd : C(X × Y,Y)) c) := by
  obtain ⟨p,rfl⟩ := geometricSingularH1_representedByLoop (x,y) c
  have eq : (p.map continuous_fst).prod (p.map continuous_snd) = p := Path.ext rfl
  have v := spin_product_loop_class (p.map continuous_fst) (p.map continuous_snd)
  rw [eq] at v
  refine v.trans ?_
  congr 1
  · apply congrArg (geometricSingularH1Map (spinProductLeft y))
    rw [geometricLoopHomologyClass_map]
    apply congrArg geometricLoopHomologyClass
    ext t
    rfl
  · apply congrArg (geometricSingularH1Map (spinProductRight x))
    rw [geometricLoopHomologyClass_map]
    apply congrArg geometricLoopHomologyClass
    ext t
    rfl

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.geometric_H1_product_slices
