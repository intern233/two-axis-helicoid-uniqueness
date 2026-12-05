import TwoAxisHelicoid.PaperTheOpenMaterialHalfStripIsAPlaneAndCarriesTheSameFiniteNodalComponents
import Mathlib.Topology.Path
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval

def materialLowerHalfAngle (t:unitInterval):unitInterval:=
  ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def materialUpperHalfAngle (t:unitInterval):unitInterval:=
  ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem material_half_angles_are_continuous:Continuous materialLowerHalfAngle ∧ Continuous materialUpperHalfAngle:=by
  constructor
  · unfold materialLowerHalfAngle;fun_prop
  · unfold materialUpperHalfAngle;fun_prop

theorem the_two_halves_split_every_interior_material_angle (t:unitInterval)(hp:0<(t:ℝ))(hl:(t:ℝ)<1):
    (∃s:unitInterval,0<(s:ℝ) ∧ (s:ℝ)<1 ∧ materialLowerHalfAngle s=t) ∨
    t=materialLowerHalfAngle 1 ∨
    (∃s:unitInterval,0<(s:ℝ) ∧ (s:ℝ)<1 ∧ materialUpperHalfAngle s=t):=by
  rcases lt_trichotomy (t:ℝ) (1/2) with lo|eq|hi
  · left
    let s:unitInterval:=⟨2*(t:ℝ),by constructor <;> linarith⟩
    refine ⟨s,by change 0<2*(t:ℝ);linarith,by change 2*(t:ℝ)<1;linarith,Subtype.ext ?_⟩
    change 2*(t:ℝ)/2=(t:ℝ);ring
  · exact Or.inr (Or.inl (Subtype.ext eq))
  · right;right
    let s:unitInterval:=⟨2*(t:ℝ)-1,by constructor <;> linarith⟩
    refine ⟨s,by change 0<2*(t:ℝ)-1;linarith,by change 2*(t:ℝ)-1<1;linarith,Subtype.ext ?_⟩
    change (1+(2*(t:ℝ)-1))/2=(t:ℝ);ring

/-- Two real material half-graphs with an exactly common radial edge
yield a single continuous doubled strip. Both original parametrizations
are recovered exactly, including their end vertices. -/
theorem two_material_half_strips_with_a_common_edge_glue_continuously
    {R Z:Type*}[TopologicalSpace R][TopologicalSpace Z]
    (f g:C(unitInterval×R,Z))(edge:∀r:R,f (1,r)=g (0,r)):
    ∃G:C(unitInterval×R,Z),∀(t:unitInterval)(r:R),
      G (materialLowerHalfAngle t,r)=f (t,r) ∧ G (materialUpperHalfAngle t,r)=g (t,r):=by
  let p:=fun r:R=>(⟨⟨fun t:unitInterval=>f (t,r),f.continuous.comp (continuous_id.prodMk continuous_const)⟩,rfl,rfl⟩:
    Path (f (0,r)) (f (1,r)))
  let q:=fun r:R=>(⟨⟨fun t:unitInterval=>g (t,r),g.continuous.comp (continuous_id.prodMk continuous_const)⟩,(edge r).symm,rfl⟩:
    Path (f (1,r)) (g (1,r)))
  let G:=fun y:unitInterval×R=>((p y.2).trans (q y.2)) y.1
  have cc:Continuous G:=(Path.trans_continuous_family p (f.continuous.comp continuous_swap) q (g.continuous.comp continuous_swap)).comp continuous_swap
  refine ⟨⟨G,cc⟩,?_⟩
  intro t r
  constructor
  · change ((p r).trans (q r)) (materialLowerHalfAngle t)=f (t,r)
    rw [Path.trans_apply,dite_eq_left (by change (t:ℝ)/2≤1/2;linarith [t.property.2])]
    apply congrArg (fun s:unitInterval=>f (s,r))
    apply Subtype.ext
    change 2*((t:ℝ)/2)=(t:ℝ);ring
  · change ((p r).trans (q r)) (materialUpperHalfAngle t)=g (t,r)
    by_cases zero:t=0
    · subst t
      have eq:materialUpperHalfAngle 0=materialLowerHalfAngle 1:=Subtype.ext (by norm_num [materialUpperHalfAngle,materialLowerHalfAngle])
      rw [eq,Path.trans_apply,dite_eq_left (by change (1:ℝ)/2≤1/2;rfl)]
      change f (_,r)=g (0,r)
      rw [←edge r]
      apply congrArg (fun s:unitInterval=>f (s,r));apply Subtype.ext
      change 2*((1:ℝ)/2)=1;norm_num
    · have pos:0<(t:ℝ):=lt_of_le_of_ne t.property.1 (fun eq=>zero (Subtype.ext eq.symm))
      rw [Path.trans_apply,dite_eq_right (by change ¬(1+(t:ℝ))/2≤1/2;linarith)]
      apply congrArg (fun s:unitInterval=>g (s,r));apply Subtype.ext
      change 2*((1+(t:ℝ))/2)-1=(t:ℝ);ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_half_angles_are_continuous
#print axioms TwoAxisHelicoid.Paper.the_two_halves_split_every_interior_material_angle
#print axioms TwoAxisHelicoid.Paper.two_material_half_strips_with_a_common_edge_glue_continuously
