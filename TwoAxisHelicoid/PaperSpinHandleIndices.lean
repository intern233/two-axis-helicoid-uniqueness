import TwoAxisHelicoid.PaperSpinSphereHandlePresentation
import TwoAxisHelicoid.PaperSpinReindexPhysicalSphere

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff
variable {Y H G:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def SpinSphereHandlePresentation.relabel (A:SpinSphereHandlePresentation Y H) (e:H≃G):SpinSphereHandlePresentation Y G:=by
  let f:=Equiv.prodCongr e (Equiv.refl Bool)
  let C:=A.center.relabelBy f
  have cp:spinSphericalPiece C A.map=spinSphericalPiece A.center A.map:=congrArg (fun s=>A.map.symm '' s) (A.center.relabel_core f)
  have cr (h:G) (b:Bool):spinSphericalPort C A.map (h,b)=spinSphericalPort A.center A.map (e.symm h,b):=rfl
  exact {
    center:=C, map:=A.map,centerTarget:=(A.center.relabel_core f).symm ▸ A.centerTarget,
    arm:=fun h=>A.arm (e.symm h),armMap:=fun h=>A.armMap (e.symm h), armTarget:=fun h=>A.armTarget (e.symm h),
    rims:=fun h b=>(cr h b).trans (A.rims (e.symm h) b),
    cover:=by
      intro y;rcases A.cover y with hy|⟨h,hy⟩
      · exact Or.inl (cp.symm ▸ hy)
      · exact Or.inr ⟨e h,by rw [e.symm_apply_apply];exact hy⟩,
    armsDisjoint:=fun h k ne=>A.armsDisjoint _ _ (fun q=>ne (e.symm.injective q)),
    intersection:=fun h=>by rw [cp,cr,cr];exact A.intersection _}

def spinHandleEquivFin {H:Type} [Finite H] {n:ℕ} (eq:Nat.card H=n):H≃Fin n:=by
  let _:=Fintype.ofFinite H
  exact Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α:=H)).symm.trans eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphereHandlePresentation.relabel
