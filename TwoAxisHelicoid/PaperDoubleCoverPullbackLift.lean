import TwoAxisHelicoid.PaperDoubleCoverSectionCriterion

/-! A map to the base of a two-sheeted covering admits a genuine global
continuous lift exactly when its induced singular H1 character vanishes. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory
open scoped Topology unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type*} [TopologicalSpace R]
    (p : R → X) (cov : IsCoveringMap p) (onto : Function.Surjective p)
    {τ : R ≃ₜ R} (free : ∀ r, τ r ≠ r) (fib : ∀ r s,p r=p s ↔ r=s ∨ r=τ s)
    (f : C(Y,X))

theorem doubleCover_trivial_mapped_loop_transport
    (zero : geometricSingularH1Map f ≫ doubleCoverMonodromyH1 p cov onto free fib=0)
    {y : Y} (q : Path y y) (e : p ⁻¹' {f y}) :
    cov.monodromy (.mk (q.map f.continuous)) e=e := by
  let γ := q.map f.continuous
  let F := cov.liftPath γ e.1 (γ.source.trans e.2.symm)
  have mon := doubleCoverMonodromyH1_loop p cov onto free fib γ F
    (fun t=>congrFun (cov.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) t)
  have van : doubleCoverMonodromyH1 p cov onto free fib (geometricLoopHomologyClass γ)=0 := by
    change doubleCoverMonodromyH1 p cov onto free fib (geometricLoopHomologyClass (q.map f.continuous))=0
    rw [←geometricLoopHomologyClass_map]
    exact congrArg (fun k : geometricSingularH1 Y ⟶ spinCoefficient=>k (geometricLoopHomologyClass q)) zero
  rw [van] at mon
  have ends : F 1=F 0 := by by_contra ne;simp [doubleCoverFiberDiff,ne] at mon
  apply Subtype.ext
  change F 1=e.1
  exact ends.trans (cov.liftPath_zero _ _ _)

theorem doubleCover_mapped_lift_of_zero [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (zero : geometricSingularH1Map f ≫ doubleCoverMonodromyH1 p cov onto free fib=0)
    (b : Y) (e : R) (he : p e=f b) : ∃! s : C(Y,R),s b=e ∧ p ∘ s=f := by
  apply cov.isLocalHomeomorph.existsUnique_continuousMap_lifts f b e he
  · intro γ start
    obtain ⟨Γ,eq,init⟩ := cov.exists_path_lifts (f.comp γ) e (by rw [ContinuousMap.comp_apply,start,he])
    exact ⟨Γ,init,eq⟩
  · intro γ γ' Γ Γ' start start' init init' lifts lifts' term
    let A : Path b (γ 1) := ⟨γ,start,rfl⟩
    let B : Path b (γ 1) := ⟨γ',start',term.symm⟩
    let z : p ⁻¹' {f b} := ⟨e,he⟩
    let Af := A.map f.continuous
    let Bf := B.map f.continuous
    have a : (cov.monodromy (.mk Af) z).1=Γ 1 := cov.monodromy_eq_apply_one (γ:=Af) (e:=z) lifts init
    have c : (cov.monodromy (.mk Bf) z).1=Γ' 1 := cov.monodromy_eq_apply_one (γ:=Bf) (e:=z) lifts' init'
    rw [←a,←c]
    apply congrArg Subtype.val
    apply (cov.monodromy_bijective (.mk Bf.symm)).injective
    change cov.monodromy (.mk (B.map f.continuous).symm) (cov.monodromy (.mk (A.map f.continuous)) z)=
      cov.monodromy (.mk (B.map f.continuous).symm) (cov.monodromy (.mk (B.map f.continuous)) z)
    simp only [←cov.monodromy_trans_apply,←Path.Homotopic.Quotient.mk_trans,Path.map_symm,←Path.map_trans]
    rw [doubleCover_trivial_mapped_loop_transport p cov onto free fib f zero,
      doubleCover_trivial_mapped_loop_transport p cov onto free fib f zero]

theorem doubleCover_mapped_lift_iff [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] :
    (∃ s : C(Y,R),p ∘ s=f) ↔ geometricSingularH1Map f ≫ doubleCoverMonodromyH1 p cov onto free fib=0 := by
  constructor
  · rintro ⟨s,eq⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨b⟩ := (inferInstance : Nonempty Y)
    obtain ⟨q,rfl⟩ := geometric_based_loop_surjective b x
    change doubleCoverMonodromyH1 p cov onto free fib (geometricSingularH1Map f (geometricLoopHomologyClass q))=0
    rw [geometricLoopHomologyClass_map]
    have h := doubleCoverMonodromyH1_loop p cov onto free fib (q.map f.continuous) (s.comp q.toContinuousMap)
      (fun t=>congrFun eq (q t))
    rw [show (s.comp q.toContinuousMap) 1=(s.comp q.toContinuousMap) 0 from congrArg s (q.target.trans q.source.symm),
      doubleCoverFiberDiff_self] at h
    exact h
  · intro van
    obtain ⟨b⟩ := (inferInstance : Nonempty Y)
    obtain ⟨e,he⟩ := onto (f b)
    obtain ⟨s,hs,_⟩ := doubleCover_mapped_lift_of_zero p cov onto free fib f van b e he
    exact ⟨s,hs.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.doubleCover_mapped_lift_iff
