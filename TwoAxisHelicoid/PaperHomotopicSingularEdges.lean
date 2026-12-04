import TwoAxisHelicoid.PaperSingularAffineEdges
import TwoAxisHelicoid.PaperGeometricLoopHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Path

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory Complex
open scoped Topology Simplicial unitInterval

variable {X:Type} [TopologicalSpace X]

/-- The singular edge of a path, modulo true singular triangle boundaries. -/
def intervalSingularEdge (u:C(unitInterval,X)) : (geometricSingularComplex X).opcycles 1 :=
  singularEdgeClass (u.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩)

theorem intervalEdge_of_plane_path (F:C(ℂ,X)) (v:C(unitInterval,ℂ)) :
    intervalSingularEdge (F.comp v)=projectedAffineEdgeClass F (v 0) (v 1) := by
  let a:C(StdSimplex ℝ (Fin 2),ℂ):=v.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩
  have h:=singularEdgeClass_eq_straight F a
  simpa only [intervalSingularEdge,ContinuousMap.comp_assoc,a,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,StdSimplex.homeomorphI_single_zero,StdSimplex.homeomorphI_single_one] using h

theorem intervalEdge_constant (x:X) : intervalSingularEdge (ContinuousMap.const unitInterval x)=0 := by
  let F:C(ℂ,X):=ContinuousMap.const _ x
  let v:C(unitInterval,ℂ):=ContinuousMap.const _ 0
  exact (intervalEdge_of_plane_path F v).trans (projectedAffineEdgeClass_refl F 0)

/-- The four boundary paths of a continuous square satisfy the signed
singular-chain relation, for every target topological space. -/
theorem square_boundary_interval_edges (H:C(unitInterval×unitInterval,X)) :
    intervalSingularEdge ⟨fun t=>H (0,t),by fun_prop⟩+
      intervalSingularEdge ⟨fun t=>H (t,1),by fun_prop⟩ =
    intervalSingularEdge ⟨fun t=>H (t,0),by fun_prop⟩+
      intervalSingularEdge ⟨fun t=>H (1,t),by fun_prop⟩ := by
  let cl:ℝ→unitInterval:=Set.projIcc 0 1 zero_le_one
  have cc:Continuous cl:=continuous_projIcc
  have eq (t:unitInterval) : cl t=t := Set.projIcc_of_mem zero_le_one t.property
  let F:C(ℂ,X):=⟨fun z=>H (cl z.im,cl z.re),H.continuous.comp ((cc.comp Complex.continuous_im).prodMk (cc.comp Complex.continuous_re))⟩
  let bot:C(unitInterval,ℂ):=⟨fun t=>⟨t,0⟩,Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.prodMk (continuous_const (y:=(0:ℝ))))⟩
  let top:C(unitInterval,ℂ):=⟨fun t=>⟨t,1⟩,Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.prodMk (continuous_const (y:=(1:ℝ))))⟩
  let left:C(unitInterval,ℂ):=⟨fun t=>⟨0,t⟩,Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_subtype_val)⟩
  let right:C(unitInterval,ℂ):=⟨fun t=>⟨1,t⟩,Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const (y:=(1:ℝ))).prodMk continuous_subtype_val)⟩
  have bottom : F.comp bot=⟨fun t=>H (0,t),by fun_prop⟩ := by ext t;change H (cl 0,cl t)=_;rw [eq,show cl 0=0 from eq 0];rfl
  have upper : F.comp top=⟨fun t=>H (1,t),by fun_prop⟩ := by ext t;change H (cl 1,cl t)=_;rw [eq,show cl 1=1 from eq 1];rfl
  have lhs : F.comp left=⟨fun t=>H (t,0),by fun_prop⟩ := by ext t;change H (cl t,cl 0)=_;rw [eq,show cl 0=0 from eq 0];rfl
  have rhs : F.comp right=⟨fun t=>H (t,1),by fun_prop⟩ := by ext t;change H (cl t,cl 1)=_;rw [eq,show cl 1=1 from eq 1];rfl
  rw [←bottom,←rhs,←lhs,←upper,intervalEdge_of_plane_path,intervalEdge_of_plane_path,
    intervalEdge_of_plane_path,intervalEdge_of_plane_path]
  change projectedAffineEdgeClass F 0 1+projectedAffineEdgeClass F 1 (⟨1,1⟩:ℂ)=
    projectedAffineEdgeClass F 0 Complex.I+projectedAffineEdgeClass F Complex.I (⟨1,1⟩:ℂ)
  rw [←projectedAffineEdgeClass_add,←projectedAffineEdgeClass_add]

theorem homotopic_paths_intervalEdge_eq {x y:X} {p q:Path x y} (h:Path.Homotopic p q) :
    intervalSingularEdge p.toContinuousMap=intervalSingularEdge q.toContinuousMap := by
  obtain ⟨H⟩:=h
  have hq:=square_boundary_interval_edges H.toContinuousMap
  have b:(⟨fun t=>H.toContinuousMap (0,t),by fun_prop⟩:C(unitInterval,X))=p.toContinuousMap := by ext t;exact H.apply_zero t
  have u:(⟨fun t=>H.toContinuousMap (1,t),by fun_prop⟩:C(unitInterval,X))=q.toContinuousMap := by ext t;exact H.apply_one t
  have l:(⟨fun t=>H.toContinuousMap (t,0),by fun_prop⟩:C(unitInterval,X))=ContinuousMap.const _ x := by ext t;exact H.source t
  have r:(⟨fun t=>H.toContinuousMap (t,1),by fun_prop⟩:C(unitInterval,X))=ContinuousMap.const _ y := by ext t;exact H.target t
  simpa only [b,u,l,r,intervalEdge_constant,zero_add,add_zero] using hq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.homotopic_paths_intervalEdge_eq
