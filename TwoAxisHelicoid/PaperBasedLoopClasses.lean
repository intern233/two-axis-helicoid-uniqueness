import TwoAxisHelicoid.PaperSimplyConnectedFirstHomology

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial unitInterval

variable {X : Type} [TopologicalSpace X]

theorem interval_edge_reverse {x y : X} (p : Path x y) :
    intervalSingularEdge p.symm.toContinuousMap = -intervalSingularEdge p.toContinuousMap := by
  have h := homotopic_paths_intervalEdge_eq (Path.Homotopic.trans_symm p)
  rw [intervalEdge_trans] at h
  have z : intervalSingularEdge (Path.refl x).toContinuousMap = 0 := intervalEdge_constant x
  rw [z] at h
  exact eq_neg_of_add_eq_zero_right h

theorem geometric_loop_class_refl (x : X) : geometricLoopHomologyClass (Path.refl x) = 0 := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_zero,geometricLoopHomologyClass_opcycles]
  exact intervalEdge_constant x

theorem geometric_loop_class_trans {x : X} (p q : Path x x) :
    geometricLoopHomologyClass (p.trans q) = geometricLoopHomologyClass p + geometricLoopHomologyClass q := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_add,geometricLoopHomologyClass_opcycles,geometricLoopHomologyClass_opcycles,geometricLoopHomologyClass_opcycles]
  exact intervalEdge_trans p q

/-- The image of the actual based loops in first singular homology is a
submodule, since path concatenation represents addition and the coefficients
are exactly zero and one. -/
def basedLoopSubmodule (b : X) : Submodule (ZMod 2) (geometricSingularH1 X) where
  carrier := range (geometricLoopHomologyClass (x := b))
  zero_mem' := ⟨Path.refl b,geometric_loop_class_refl b⟩
  add_mem' := by
    rintro a c ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p.trans q,geometric_loop_class_trans p q⟩
  smul_mem' := by
    rintro k a ⟨p,rfl⟩
    fin_cases k
    · refine ⟨Path.refl b,?_⟩
      change geometricLoopHomologyClass (Path.refl b) = (0 : ZMod 2) • geometricLoopHomologyClass p
      rw [zero_smul,geometric_loop_class_refl]
    · refine ⟨p,?_⟩
      change geometricLoopHomologyClass p = (1 : ZMod 2) • geometricLoopHomologyClass p
      rw [one_smul]

def singularEdgeIntervalPath (s : C(StdSimplex ℝ (Fin 2),X)) :
    Path (s (.single 0)) (s (.single 1)) :=
  ⟨s.comp ⟨StdSimplex.homeomorphI.symm,StdSimplex.homeomorphI.symm.continuous⟩,by simp,by simp⟩

theorem singularEdgeIntervalPath_edge (s : C(StdSimplex ℝ (Fin 2),X)) :
    intervalSingularEdge (singularEdgeIntervalPath s).toContinuousMap = singularEdgeClass s := by
  apply congrArg singularEdgeClass
  ext t
  exact congrArg s (StdSimplex.homeomorphI.symm_apply_apply t)

def chosenClosedSimplexLoop (b : X) (p : ∀ y : X, Path b y) (s : C(StdSimplex ℝ (Fin 2),X)) : Path b b :=
  ((p (s (.single 0))).trans (singularEdgeIntervalPath s)).trans (p (s (.single 1))).symm

theorem chosenClosedSimplexLoop_edge (b : X) (p : ∀ y : X, Path b y)
    (s : C(StdSimplex ℝ (Fin 2),X)) :
    (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass (chosenClosedSimplexLoop b p s)) =
      singularEdgeClass s - (intervalSingularEdge (p (s (.single 1))).toContinuousMap -
        intervalSingularEdge (p (s (.single 0))).toContinuousMap) := by
  rw [geometricLoopHomologyClass_opcycles]
  change intervalSingularEdge (chosenClosedSimplexLoop b p s).toContinuousMap = _
  rw [chosenClosedSimplexLoop,intervalEdge_trans, intervalEdge_trans,
    interval_edge_reverse,singularEdgeIntervalPath_edge]
  abel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.chosenClosedSimplexLoop_edge
