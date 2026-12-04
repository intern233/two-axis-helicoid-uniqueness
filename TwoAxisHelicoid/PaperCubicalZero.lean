import TwoAxisHelicoid.PaperCubicalSignCell
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UnitInterval

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper.Cubical
open Set Metric Filter Topology
open scoped Topology

private def node (n k:ℕ) : unitInterval :=
  ⟨(min k (n+1):ℕ)/(n+1:ℝ),by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast min_le_right k (n+1)⟩

private theorem node_zero (n:ℕ):node n 0=0:=Subtype.ext (by simp [node])

private theorem node_top (n:ℕ):node n (n+1)=1:=Subtype.ext (by simp [node]; positivity)

private theorem node_distance (n p q:ℕ) (lo:p≤q) (hi:q≤p+1):
    dist (node n q) (node n p)≤1/(n+1:ℝ):=by
  change |((min q (n+1):ℕ):ℝ)/(n+1:ℝ)-((min p (n+1):ℕ):ℝ)/(n+1:ℝ)|≤_
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0<(n+1:ℝ)),div_le_div_iff_of_pos_right (by positivity)]
  rw [abs_le]
  have a:min p (n+1)≤min q (n+1):=by omega
  have b:min q (n+1)≤min p (n+1)+1:=by omega
  have ar:((min p (n+1):ℕ):ℝ)≤(min q (n+1):ℕ):=by exact_mod_cast a
  have br:((min q (n+1):ℕ):ℝ)≤(min p (n+1):ℕ)+1:=by exact_mod_cast b
  constructor <;> linarith

private def sample (n:ℕ) (v:Vertex):Fin 3→unitInterval:=
  ![node n v.1,node n v.2.1,node n v.2.2]

private theorem sample_distance (n:ℕ) {p q:Vertex} (cell:InCell p q):
    dist (sample n q) (sample n p)≤1/(n+1:ℝ):=by
  apply (dist_pi_le_iff (by positivity)).mpr
  obtain ⟨i0,i1,j0,j1,k0,k1⟩:=cell
  intro d
  fin_cases d
  · exact node_distance n _ _ i0 i1
  · exact node_distance n _ _ j0 j1
  · exact node_distance n _ _ k0 k1

/-- Three-dimensional strict Poincaré–Miranda, derived from the finite
cubical boundary formula and the Lebesgue number of a sign cover. -/
theorem continuous_cube_opposite_faces_zero (f:(Fin 3→unitInterval)→Fin 3→ℝ)
    (cont:Continuous f) (low:∀x i,x i=0 → f x i<0) (high:∀x i,x i=1 → 0<f x i):
    ∃x,f x=0:=by
  classical
  by_contra miss
  let U:=fun e:Fin 3×Bool=>if e.2 then {x|0<f x e.1} else {x|f x e.1<0}
  have op(e):IsOpen (U e):=by
    have c:Continuous (fun x=>f x e.1):=(continuous_apply e.1).comp cont
    rcases e with ⟨i,b⟩
    cases b
    · exact isOpen_lt c continuous_const
    · exact isOpen_lt continuous_const c
  have cover:(univ:Set (Fin 3→unitInterval))⊆⋃e,U e:=by
    intro x _
    have nz:∃i,f x i≠0:=by by_contra! h; exact miss ⟨x,funext h⟩
    obtain ⟨i,vi⟩:=nz
    rcases lt_or_gt_of_ne vi with m|p
    · exact mem_iUnion.mpr ⟨(i,false),m⟩
    · exact mem_iUnion.mpr ⟨(i,true),p⟩
  obtain ⟨δ,dp,near⟩:=lebesgue_number_lemma_of_metric isCompact_univ op cover
  obtain ⟨n,step⟩:=exists_nat_one_div_lt dp
  let label:=fun i:Fin 3=>fun v:Vertex=> if 0<f (sample n v) i then (1:ℝ) else 0
  have l0 (v:Vertex) (i:Fin 3) (eq:sample n v i=0):label i v=0:=ite_eq_right (low _ i eq).not_gt
  have l1 (v:Vertex) (i:Fin 3) (eq:sample n v i=1):label i v=1:=ite_eq_left (high _ i eq)
  obtain ⟨i,_,j,_,k,_,ha,hb,hc⟩:=exists_three_varying_labels (n+1) (label 0) (label 1) (label 2)
    (fun _ _=>l0 _ 0 (node_zero n)) (fun _ _=>l1 _ 0 (node_top n))
    (fun _ _=>l0 _ 1 (node_zero n)) (fun _ _=>l1 _ 1 (node_top n))
    (fun _ _=>l0 _ 2 (node_zero n)) (fun _ _=>l1 _ 2 (node_top n))
  let p:Vertex:=(i,j,k)
  obtain ⟨⟨d,b⟩,all⟩:=near (sample n p) (mem_univ _)
  have cp:=all (mem_ball_self dp)
  have same:ConstantInCell (label d) p:=by
    intro v hv
    have cv:=all (mem_ball.mpr ((sample_distance n hv).trans_lt step))
    cases b
    · change f (sample n p) d<0 at cp
      change f (sample n v) d<0 at cv
      simp only [label,ite_eq_right cv.not_gt,ite_eq_right cp.not_gt]
    · change 0<f (sample n p) d at cp
      change 0<f (sample n v) d at cv
      simp only [label,ite_eq_left cv,ite_eq_left cp]
  fin_cases d
  · exact ha same
  · exact hb same
  · exact hc same

end TwoAxisHelicoid.Paper.Cubical
#print axioms TwoAxisHelicoid.Paper.Cubical.continuous_cube_opposite_faces_zero

