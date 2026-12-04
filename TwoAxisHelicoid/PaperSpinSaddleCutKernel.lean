import TwoAxisHelicoid.PaperSpinSaddleCutPresentation
import TwoAxisHelicoid.PaperSpinSaddleCutSeams

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Complex Filter Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f w:Y→ℝ} {h s a d:ℝ}
  {c:PartialDiffeomorph Rp Rp Y ℂ ∞} {I:Type} {sw:Bool}
variable (K:SpinSaddleCutData f w h s a c) (D:SpinSaddleExteriorCoordinates f h a c sw I)

def SpinSaddleSeam (v:spinSaddleClosedCore s a d) (x:SpinMorseExteriorParameters I × Icc (-d) d) (sw:Bool) : Prop :=
  v.1.2=x.2.1 ∧ ∃ n last:Bool,x.1=Sum.inr (n,spinSaddleCutEndpoint last) ∧ v.1.1=spinMorseArmPoint (spinSaddleCutDirection sw n last) (3*a)

theorem SpinSaddleCutData.insertCore_injective : Injective (K.insertCore (d:=d)) := by
  intro v u eq
  have vt:v.1.1∈c.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) v.2.1)
  have ut:u.1.1∈c.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) u.2.1)
  have base:c.symm v.1.1=c.symm u.1.1:=congrArg (fun v:spinLocalizedMorseBand f w h d=>v.1.1) eq
  have coord := (c.right_inv vt).symm.trans ((congrArg c base).trans (c.right_inv ut))
  exact Subtype.ext (Prod.ext coord (congrArg (fun v:spinLocalizedMorseBand f w h d=>v.1.2) eq))

theorem SpinSaddleCutData.insertOutside_injective : Injective (K.insertOutside D (d:=d)) := by
  intro x y eq
  exact Prod.ext (D.outside.injective (Subtype.ext (congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.1) eq)))
    (Subtype.ext (congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.2) eq))

theorem SpinSaddleCutData.insert_seam (sn:s≠0) (v:spinSaddleClosedCore s a d) (x:SpinMorseExteriorParameters I × Icc (-d) d) :
    K.insertCore v=K.insertOutside D x ↔ SpinSaddleSeam v x sw := by
  have vt:v.1.1∈c.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) v.2.1)
  let y:=c.symm v.1.1
  have src:y∈c.source:=c.map_target vt
  have cz:c y=v.1.1:=c.right_inv vt
  constructor
  · intro eq
    have base:y=(D.outside x.1).1:=congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.1) eq
    have ext:y∈(f ⁻¹' {h}) \ spinSaddleCutSquare c a:=base ▸ (D.outside x.1).2
    have fh:f y=h:=ext.1
    have quad:=K.quadratic y src
    rw [fh,cz] at quad
    have diag:v.1.1.re^2=v.1.1.im^2:=sub_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp quad.symm)).resolve_left sn)
    have rad:spinMorseCrossRadius v.1.1=3*a:=by
      apply le_antisymm v.2.1
      by_contra! less
      have cmp:=max_lt_iff.mp less
      exact ext.2 ⟨src,cz ▸ cmp.1,cz ▸ cmp.2⟩
    obtain ⟨i,zi⟩:=spinSaddleEdge_is_arm diag rad
    obtain ⟨⟨n,last⟩,idx⟩:=spinSaddleCutDirection_surjective sw i
    have pin:v.1.1=spinMorseArmPoint (spinSaddleCutDirection sw n last) (3*a):=zi.trans (congrArg (fun j=>spinMorseArmPoint j (3*a)) idx.symm)
    refine ⟨congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.2) eq,n,last,?_,pin⟩
    apply D.outside.injective
    apply Subtype.ext
    exact base.symm.trans ((congrArg c.symm pin).trans (spinSaddleExteriorCoordinates_endpoints D K.positive n last).symm)
  · rintro ⟨time,n,last,xx,zz⟩
    apply Subtype.ext
    apply Prod.ext _ time
    change c.symm v.1.1=(D.outside x.1).1
    rw [xx,zz,spinSaddleExteriorCoordinates_endpoints D K.positive]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSaddleCutData.insert_seam
