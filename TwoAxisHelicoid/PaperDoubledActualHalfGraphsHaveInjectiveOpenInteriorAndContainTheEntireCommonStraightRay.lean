import TwoAxisHelicoid.PaperTwoActualParametrizedMaterialHalfStripsWithACommonEdgeHaveAGenuineContinuousDouble
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval

/-- On the open doubled strip, the two half planes have disjoint
interiors. Their common straight edge is interior to the doubled
material chart and retains all its radial points. -/
theorem the_double_of_two_injective_polar_material_sheets_with_disjoint_interiors_is_injective
    {Z:Type*}{B:ℝ}(f g G:unitInterval×Ici B→Z)(fi:Injective f)(gi:Injective g)
    (glue:∀(t:unitInterval)(r:Ici B),G (materialLowerHalfAngle t,r)=f (t,r) ∧ G (materialUpperHalfAngle t,r)=g (t,r))
    (disj:∀t u:unitInterval,0<(t:ℝ)→(t:ℝ)<1→0<(u:ℝ)→(u:ℝ)<1→∀r q:Ici B,f (t,r)≠g (u,q)):
    InjOn G (openMaterialPolarStrip B) ∧ ∀r:Ici B,B<(r:ℝ)→f (1,r)∈G '' openMaterialPolarStrip B:=by
  have mid:materialLowerHalfAngle 1=materialUpperHalfAngle 0:=Subtype.ext (by norm_num [materialLowerHalfAngle,materialUpperHalfAngle])
  have edge(r:Ici B):f (1,r)=g (0,r):=by rw [←(glue 1 r).1,mid,(glue 0 r).2]
  let A:=fun p:unitInterval×Ici B=>(materialLowerHalfAngle p.1,p.2)
  let C:=fun p:unitInterval×Ici B=>(materialUpperHalfAngle p.1,p.2)
  have abit(p:unitInterval×Ici B):G (A p)=f p:=(glue _ _).1
  have cbit(p:unitInterval×Ici B):G (C p)=g p:=(glue _ _).2
  have sameA(p q:unitInterval×Ici B)(eq:G (A p)=G (A q)):A p=A q:=congrArg A (fi ((abit p).symm.trans (eq.trans (abit q))))
  have sameC(p q:unitInterval×Ici B)(eq:G (C p)=G (C q)):C p=C q:=congrArg C (gi ((cbit p).symm.trans (eq.trans (cbit q))))
  have split(w:unitInterval×Ici B)(hw:w∈openMaterialPolarStrip B):
      (∃t:unitInterval,0<(t:ℝ) ∧ (t:ℝ)<1 ∧ w=A (t,w.2)) ∨ w=A (1,w.2) ∨
      (∃t:unitInterval,0<(t:ℝ) ∧ (t:ℝ)<1 ∧ w=C (t,w.2)):=by
    rcases the_two_halves_split_every_interior_material_angle w.1 hw.1 hw.2.1 with ⟨u,h1,h2,eq⟩|eq|⟨u,h1,h2,eq⟩
    · exact Or.inl ⟨u,h1,h2,Prod.ext eq.symm rfl⟩
    · exact Or.inr (Or.inl (Prod.ext eq rfl))
    · exact Or.inr (Or.inr ⟨u,h1,h2,Prod.ext eq.symm rfl⟩)
  have mm(r:Ici B):A (1,r)=C (0,r):=Prod.ext mid rfl
  constructor
  · intro p hp q hq hit
    have transfer {p' q':unitInterval×Ici B}(ep:p=p')(eq:q=q')(ok:G p'=G q'→p'=q'):p=q:=ep.trans ((ok (ep ▸ eq ▸ hit)).trans eq.symm)
    rcases split p hp with ⟨t,t0,t1,pt⟩|pt|⟨t,t0,t1,pt⟩ <;> rcases split q hq with ⟨u,u0,u1,qu⟩|qu|⟨u,u0,u1,qu⟩
    · exact transfer pt qu (sameA _ _)
    · exact transfer pt qu (sameA _ _)
    · exact transfer pt qu (fun eq=>(disj t u t0 t1 u0 u1 _ _ ((abit _).symm.trans (eq.trans (cbit _)))).elim)
    · exact transfer pt qu (sameA _ _)
    · exact transfer pt qu (sameA _ _)
    · exact transfer (pt.trans (mm _)) qu (sameC _ _)
    · exact transfer pt qu (fun eq=>(disj u t u0 u1 t0 t1 _ _ ((abit _).symm.trans (eq.symm.trans (cbit _)))).elim)
    · exact transfer pt (qu.trans (mm _)) (sameC _ _)
    · exact transfer pt qu (sameC _ _)
  · intro r rp
    exact ⟨A (1,r),⟨by norm_num [A,materialLowerHalfAngle],by norm_num [A,materialLowerHalfAngle],rp⟩,abit _⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_double_of_two_injective_polar_material_sheets_with_disjoint_interiors_is_injective
