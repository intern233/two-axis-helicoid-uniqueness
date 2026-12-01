import TwoAxisHelicoid.TorusActualLifts

/-!
# Genuine torus loop classes and lattice displacement

This constructs the actual fundamental-group isomorphism using the simply
connected complex-plane covering. It does not define homology as endpoint
displacement. In particular the lift formula, lift independence, and
homotopy invariance are consequences of the covering theorem.
-/

namespace TwoAxisHelicoid
open Complex Set
open unitInterval

private theorem quotient_cover (L : PeriodPair) :
    IsAddQuotientCoveringMap (periodTorusProjection L) L.lattice := by
  have hd : IsDiscrete (L.lattice.toAddSubgroup : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology L.lattice))
  exact L.lattice.toAddSubgroup.isAddQuotientCoveringMap_of_comm hd

/-- The actual fundamental group, not a replacement quotient of paths. -/
noncomputable def paperTorusFundamentalGroupIso (L : PeriodPair) (z : ℂ) :
    FundamentalGroup (PeriodTorus L) (periodTorusProjection L z) ≃* Multiplicative L.lattice :=
  ((quotient_cover L).fundamentalGroupEquiv ⟨z,rfl⟩).trans MulOpposite.opMulEquiv.symm

/-- Every continuous lift of a genuine torus loop computes the same actual
fundamental-group element by its terminal displacement. -/
theorem paperTorusFundamentalGroupIso_lift (L : PeriodPair) (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(I,ℂ)) (hf : periodTorusProjection L ∘ f = γ) :
    (((paperTorusFundamentalGroupIso L z) (.of (.mk γ))).toAdd : ℂ) = f 1-f 0 := by
  have h0 : periodTorusProjection L (f 0)=periodTorusProjection L z :=
    congrFun hf 0 |>.trans γ.source
  have h1 : periodTorusProjection L (f 1)=periodTorusProjection L z :=
    congrFun hf 1 |>.trans γ.target
  have hmem : f 1-f 0 ∈ L.lattice :=
    (periodTorusProjection_eq_iff L (f 0) (f 1)).mp (h0.trans h1.symm)
  let ω : L.lattice := ⟨f 1-f 0,hmem⟩
  have h := (quotient_cover L).fundamentalGroupToMulOpposite_apply_mk_eq
    (e := ⟨f 0,h0⟩) (g := Multiplicative.ofAdd ω) hf rfl (by
      change f 1=(f 1-f 0)+f 0
      exact (sub_add_cancel _ _).symm)
  change (((quotient_cover L).fundamentalGroupEquiv ⟨z,rfl⟩ (.of (.mk γ))).unop.toAdd : ℂ)=_
  rw [(quotient_cover L).fundamentalGroupEquiv_eq ⟨z,rfl⟩ ⟨f 0,h0⟩]
  exact congrArg (fun g : (Multiplicative L.lattice)ᵐᵒᵖ => (g.unop.toAdd : ℂ)) h

/-- Independence from every choice of continuous lift. -/
theorem paper_torus_loop_lift_displacement_independent (L : PeriodPair) (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f g : C(I,ℂ)) (hf : periodTorusProjection L ∘ f = γ)
    (hg : periodTorusProjection L ∘ g = γ) : f 1-f 0=g 1-g 0 :=
  (paperTorusFundamentalGroupIso_lift L z γ f hf).symm.trans
    (paperTorusFundamentalGroupIso_lift L z γ g hg)

/-- Loop concatenation becomes addition of actual lattice displacement. -/
theorem paperTorusFundamentalGroupIso_add (L : PeriodPair) (z : ℂ)
    (α β : FundamentalGroup (PeriodTorus L) (periodTorusProjection L z)) :
    (paperTorusFundamentalGroupIso L z (α*β)).toAdd =
      (paperTorusFundamentalGroupIso L z α).toAdd+
      (paperTorusFundamentalGroupIso L z β).toAdd := by
  rw [map_mul]
  rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paperTorusFundamentalGroupIso_lift
#print axioms TwoAxisHelicoid.paper_torus_loop_lift_displacement_independent
