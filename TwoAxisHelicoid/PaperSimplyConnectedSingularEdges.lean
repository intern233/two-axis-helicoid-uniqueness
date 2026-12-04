import TwoAxisHelicoid.PaperHomotopicSingularEdges

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory Complex
open scoped Topology Simplicial unitInterval

variable {X:Type} [TopologicalSpace X]

/-- Concatenation of paths adds their genuine singular edge classes,
before passing to closed cycles. -/
theorem intervalEdge_trans {x y z:X} (u:Path x y) (v:Path y z) :
    intervalSingularEdge (u.trans v).toContinuousMap =
      intervalSingularEdge u.toContinuousMap+intervalSingularEdge v.toContinuousMap := by
  let F:C(ℂ,X):=⟨fun z=>(u.trans v).extend z.re,(u.trans v).continuous_extend.comp Complex.continuous_re⟩
  let all:C(unitInterval,ℂ):=⟨fun t=>((t:ℝ):ℂ),by fun_prop⟩
  let first:C(unitInterval,ℂ):=⟨fun t=>(((t:ℝ)/2:ℝ):ℂ),by fun_prop⟩
  let last:C(unitInterval,ℂ):=⟨fun t=>((((t:ℝ)+1)/2:ℝ):ℂ),by fun_prop⟩
  have total:F.comp all=(u.trans v).toContinuousMap := by
    ext t
    exact (u.trans v).extend_extends' t
  have f:F.comp first=u.toContinuousMap := by
    ext t
    change (u.trans v).extend ((t:ℝ)/2)=u t
    rw [Path.extend_trans_of_le_half u v (by linarith [t.property.2])]
    rw [show 2*((t:ℝ)/2)=(t:ℝ) by ring]
    exact u.extend_extends' t
  have g:F.comp last=v.toContinuousMap := by
    ext t
    change (u.trans v).extend (((t:ℝ)+1)/2)=v t
    rw [Path.extend_trans_of_half_le u v (by linarith [t.property.1])]
    rw [show 2*(((t:ℝ)+1)/2)-1=(t:ℝ) by ring]
    exact v.extend_extends' t
  rw [←total,←f,←g,intervalEdge_of_plane_path,intervalEdge_of_plane_path,intervalEdge_of_plane_path]
  have a:first 0=all 0:=by apply Complex.ext <;> norm_num [first,all]
  have b:last 1=all 1:=by apply Complex.ext <;> norm_num [last,all]
  have c:last 0=first 1:=by apply Complex.ext <;> norm_num [last,first]
  rw [a,b,c,←projectedAffineEdgeClass_add]

/-- In a simply connected target every singular edge differs from zero
by just the endpoint correction for chosen paths from a single vertex. -/
theorem simply_connected_singular_edge_difference [SimplyConnectedSpace X] (base:X)
    (paths:∀ y:X,Path base y) (simplex:C(StdSimplex ℝ (Fin 2),X)) :
    singularEdgeClass simplex=
      intervalSingularEdge (paths (simplex (.single 1))).toContinuousMap-
      intervalSingularEdge (paths (simplex (.single 0))).toContinuousMap := by
  let p:Path (simplex (.single 0)) (simplex (.single 1)) :=
    ⟨simplex.comp ⟨StdSimplex.homeomorphI.symm,StdSimplex.homeomorphI.symm.continuous⟩,by simp,by simp⟩
  have eq : intervalSingularEdge p.toContinuousMap=singularEdgeClass simplex := by
    apply congrArg singularEdgeClass
    ext t
    exact congrArg simplex (StdSimplex.homeomorphI.symm_apply_apply t)
  have h:=homotopic_paths_intervalEdge_eq (SimplyConnectedSpace.paths_homotopic
    ((paths (simplex (.single 0))).trans p) (paths (simplex (.single 1))))
  rw [intervalEdge_trans,eq] at h
  exact eq_sub_iff_add_eq.mpr (by rwa [add_comm])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.simply_connected_singular_edge_difference
