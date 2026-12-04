import TwoAxisHelicoid.PaperSpinDivisorScalarReconstruction

set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint ContDiff Manifold
namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

/-- Extend an affine scalar to the plane-pair arguments used by the divisor
calculation. Values outside the actual curve are discarded by restriction. -/
def affineScalar (r : B.Curve→ℂ) (x y : ℂ) : ℂ := open Classical in
  if h : (x,y)∈spinBranchAffineCurve B.S then r (B.incl ⟨(x,y),h⟩) else 0

theorem affineScalar_read (r : B.Curve→ℂ) (q : SpinAffineSheet B.S) :
    B.affineScalar r q.val.1 q.val.2=r (B.incl q) := by
  classical
  simp only [affineScalar,dite_eq_left q.property]

theorem affineScalar_at_infinity (r : B.Curve→ℂ) {w : ℂ} (nw : w≠0) :
    B.affineScalar r (spinBranchInfinityParam B.S B.g w).1 (spinBranchInfinityParam B.S B.g w).2=
      r (B.atInfinity.symm w) := by
  rw [←B.infinity_inverse nw]
  change B.affineScalar r (B.xy (B.E.filledInverse w)).1 (B.xy (B.E.filledInverse w)).2=r (B.E.filledInverse w)
  simp only [PuncturedComplexEnd.filledInverse,ite_eq_right nw]
  exact B.affineScalar_read r _

theorem affineScalar_at_ramification (r : B.Curve→ℂ) (e : B.S) (w : ℂ) :
    B.affineScalar r (spinBranchRamificationParam B.S e w).1 (spinBranchRamificationParam B.S e w).2=
      r ((B.finiteParameter e).symm w) :=
  B.affineScalar_read r ⟨_,spinBranchRamificationParam_on_curve B.S e.property w⟩

theorem infinity_order_iff (D : Finset ℂ) {w v h : ℂ} (nw : w≠0) :
    w^B.infinityMultiplicity D*v=h ↔ v*w^B.g=w^(D.card+1)*h := by
  rw [infinityMultiplicity,zpow_sub₀ nw,zpow_natCast,zpow_natCast]
  field_simp

/-- In the actual atlas of the compact curve the genuine divisor-line germ
condition is equivalent to the two explicit scalar conditions at every
finite sheet and at infinity. -/
theorem scalar_germs_iff {D : Finset ℂ} (sub : D⊆B.S) (r : B.Curve→ℂ) :
    SpinDivisorScalarGerms (B.evenDifferential sub) r ↔
      SpinBranchFiniteSection B.S D (B.affineScalar r) ∧
      SpinBranchInfinitySection B.S D B.g (B.affineScalar r) := by
  classical
  let A := B.evenDifferential sub
  have regular (x y : ℂ) (hx : x∉B.S) (hc : (x,y)∈spinBranchAffineCurve B.S) :
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω r (B.incl ⟨(x,y),hc⟩) ↔
        AnalyticAt ℂ (fun z=>B.affineScalar r z (spinBranchLocalSquareRoot B.S x y z)) x := by
    let q : SpinAffineSheet B.S := ⟨(x,y),hc⟩
    let a := spinAffineRegularChart B.S x y hx hc
    let c := B.finiteChart a
    have src : B.incl q∈c.source := (finiteOnePointChart_coe_source _ _).mpr (spinAffineRegularChart_center B.S q hx)
    have image : c (B.incl q)=x := rfl
    have target : x∈c.target := image ▸ c.map_source src
    have back : c.symm x=B.incl q := image ▸ c.left_inv src
    let f := fun z=>B.affineScalar r z (spinBranchLocalSquareRoot B.S x y z)
    have pair : f=r ∘ c.symm := funext fun z=>B.affineScalar_read r ⟨(z,spinBranchLocalSquareRoot B.S x y z),spinBranchLocalSquareRoot_square hx hc z⟩
    change _ ↔ AnalyticAt ℂ f x
    constructor
    · intro hol
      have p : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω r (c.symm x) := back ▸ hol
      rw [pair]
      exact (p.comp x (contMDiffAt_symm_of_mem_maximalAtlas (B.finiteChart_maximal a) target)).contDiffAt.analyticAt
    · intro hol
      have p := hol.contDiffAt.contMDiffAt.comp (B.incl q) (contMDiffAt_of_mem_maximalAtlas (B.finiteChart_maximal a) src)
      apply p.congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds src] with z hz
      change r z=f (c z)
      rw [pair,Function.comp_apply,c.left_inv hz]
  have finite (e : B.S) (w : ℂ) (nw : w≠0) (h : ℂ→ℂ) :
      w^B.finiteMultiplicity D e*r ((B.finiteParameter e).symm w)=h w ↔
        B.affineScalar r (spinBranchRamificationParam B.S e w).1 (spinBranchRamificationParam B.S e w).2 =
          if (e:ℂ)∈D then h w/w else h w := by
    rw [B.affineScalar_at_ramification]
    by_cases he : (e:ℂ)∈D
    · simp only [finiteMultiplicity,he,ite_true,zpow_one,eq_div_iff nw]
      rw [mul_comm]
    · simp [finiteMultiplicity,he]
  have rep (i : Option B.S) : A.c (B.markEquiv i)=B.chartByIndex i ∧ A.k (B.markEquiv i)=B.multiplicityByIndex D i := by
    change B.chartByIndex (B.markEquiv.symm (B.markEquiv i))=_ ∧ B.multiplicityByIndex D (B.markEquiv.symm (B.markEquiv i))=_
    simp
  change SpinDivisorScalarGerms A r ↔ _
  constructor
  · rintro ⟨normal,marks⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x hx y hc
      exact (regular x y hx hc).mp (normal _ (fun hm=>hx ((B.belongs_marks _).mp hm)))
    · intro e he
      obtain ⟨h,hh,order⟩ := marks (B.markEquiv (some ⟨e,he⟩))
      refine ⟨h,hh,?_⟩
      filter_upwards [order,self_mem_nhdsWithin] with w hw nw
      apply (finite ⟨e,he⟩ w nw h).mp
      simpa only [(rep (some ⟨e,he⟩)).1,(rep (some ⟨e,he⟩)).2,chartByIndex,multiplicityByIndex,Option.elim] using hw
    · obtain ⟨h,hh,order⟩ := marks (B.markEquiv none)
      refine ⟨h,hh,?_⟩
      filter_upwards [order,self_mem_nhdsWithin] with w hw nw
      rw [B.affineScalar_at_infinity r nw]
      apply (B.infinity_order_iff D nw).mp
      simpa only [(rep none).1,(rep none).2,chartByIndex,multiplicityByIndex,Option.elim] using hw
  · rintro ⟨⟨normal,branch⟩,h,hh,infty⟩
    refine ⟨?_,?_⟩
    · intro p hp
      cases p using OnePoint.rec with
      | infty => exact False.elim (hp (Finset.mem_insert_self _ _))
      | coe q =>
        have away := fun hx=>hp ((B.belongs_marks q).mpr hx)
        exact (regular q.val.1 q.val.2 away q.property).mpr (normal _ away _ q.property)
    · intro a
      obtain ⟨i,rfl⟩ := B.markEquiv.surjective a
      rw [(rep i).1,(rep i).2]
      cases i with
      | none =>
        refine ⟨h,hh,?_⟩
        filter_upwards [infty,self_mem_nhdsWithin] with w hw nw
        apply (B.infinity_order_iff D nw).mpr
        rw [B.affineScalar_at_infinity r nw] at hw
        exact hw
      | some e =>
        obtain ⟨v,hv,order⟩ := branch e e.property
        refine ⟨v,hv,?_⟩
        filter_upwards [order,self_mem_nhdsWithin] with w hw nw
        exact (finite e w nw v).mpr hw

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.infinity_order_iff
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.scalar_germs_iff
