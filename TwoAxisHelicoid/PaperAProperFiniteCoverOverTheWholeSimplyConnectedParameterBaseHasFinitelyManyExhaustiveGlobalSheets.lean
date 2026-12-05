import TwoAxisHelicoid.PaperEverythingBetweenTwoFarEquatorialMaterialWallsFormsOneProperFiniteCoverOverTheirFullBase
import Mathlib.Topology.Homotopy.Lifting
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- A finite fiber in a covering of a simply connected locally path
connected base indexes a finite global family of continuous sections.
At each parameter the enumeration gives the entire fiber exactly once. -/
theorem a_covering_with_one_finite_fiber_over_a_simply_connected_base_has_finitely_many_exhaustive_global_sections
    {E B:Type*}[TopologicalSpace E][TopologicalSpace B][SimplyConnectedSpace B][LocallyPathConnectedSpace B]
    (p:E→B)(cov:IsCoveringMap p)(o:B)(fin:(p ⁻¹' {o}).Finite):
    ∃n:ℕ,∃g:Fin n→C(B,E),(∀j b,p (g j b)=b) ∧
      (∀b,Injective (fun j=>g j b)) ∧ ∀e,∃j,g j (p e)=e:=by
  classical
  let F:=p ⁻¹' {o}
  let _:Fintype F:=fin.fintype
  let J:Fin (Fintype.card F)≃F:= (Fintype.equivFin F).symm
  have ex(e:F):∃! G:C(B,E),G o=e.1 ∧ p ∘ G=ContinuousMap.id B:=cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) o e.1 e.2
  let G:=fun e:F=>Classical.choose (ex e).exists
  have g0(e:F):G e o=e.1:=(Classical.choose_spec (ex e).exists).1
  have sec(e:F):p ∘ G e=ContinuousMap.id B:=(Classical.choose_spec (ex e).exists).2
  refine ⟨Fintype.card F,fun i=>G (J i),fun i b=>congrFun (sec _) b,?_,?_⟩
  · intro b i j eq
    have uniq:=cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) b (G (J j) b) (congrFun (sec _) b)
    have all:G (J i)=G (J j):=uniq.unique ⟨eq,sec _⟩ ⟨rfl,sec _⟩
    apply J.injective
    apply Subtype.ext
    exact (g0 _).symm.trans ((congrArg (fun V:C(B,E)=>V o) all).trans (g0 _))
  · intro q
    obtain ⟨V,⟨v0,vp⟩,_⟩:=cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) (p q) q rfl
    let e:F:=⟨V o,congrFun vp o⟩
    have all:G e=V:=(ex e).unique ⟨g0 _,sec _⟩ ⟨rfl,vp⟩
    refine ⟨J.symm e,?_⟩
    change G (J (J.symm e)) (p q)=q
    rw [J.apply_symm_apply,all,v0]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_covering_with_one_finite_fiber_over_a_simply_connected_base_has_finitely_many_exhaustive_global_sections

