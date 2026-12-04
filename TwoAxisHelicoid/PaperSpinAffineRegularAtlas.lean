import TwoAxisHelicoid.PaperHyperellipticDivisorSections
import TwoAxisHelicoid.ComplexEndCompactification

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology Manifold ContDiff

abbrev SpinAffineSheet (S : Finset ℂ) := ↥(spinBranchAffineCurve S)

/-- On the actual subset of the affine plane the projection is closed and
the defining polynomial relation is preserved by limits. -/
theorem spinAffineSheet_closed (S : Finset ℂ) : IsClosed (spinBranchAffineCurve S) :=
  isClosed_eq (continuous_snd.pow 2) ((continuous_iff_continuousAt.2 fun x=>(spinBranchPolynomial_analytic S x).continuousAt).comp continuous_fst)

structure SpinAffineChart (S : Finset ℂ) where
  chart : OpenPartialHomeomorph (SpinAffineSheet S) ℂ
  read : ℂ × ℂ→ℂ
  reads : ∀ q∈chart.source,chart q=read q.val
  read_hol : ∀ q∈chart.source,AnalyticAt ℂ read q.val
  inverse_hol : ∀ z∈chart.target,AnalyticAt ℂ (fun w=> (chart.symm w).val) z

def spinBranchAnalyticUnits (u : ℂ→ℂ) := {z | AnalyticAt ℂ u z ∧ u z≠0}

theorem spinBranchAnalyticUnits_open (u : ℂ→ℂ) : IsOpen (spinBranchAnalyticUnits u) := by
  rw [isOpen_iff_mem_nhds]
  intro z h
  exact (h.1.eventually_analyticAt).and (h.1.continuousAt.eventually_ne h.2)

/-- Ordinary unramified holomorphic coordinate on either actual sheet. The
source is open by excluding the other square root within the zero set. -/
def spinAffineRegularChart (S : Finset ℂ) (x y : ℂ) (hx : x∉S) (curve : (x,y)∈spinBranchAffineCurve S) : SpinAffineChart S := by
  let u := spinBranchLocalSquareRoot S x y
  let V := spinBranchAnalyticUnits u
  have op : IsOpen V := spinBranchAnalyticUnits_open u
  let U := {q : SpinAffineSheet S | q.val.1∈V ∧ q.val.2≠ -u q.val.1}
  have sx : Continuous (fun q : SpinAffineSheet S=>q.val.1) := continuous_fst.comp continuous_subtype_val
  have sy : Continuous (fun q : SpinAffineSheet S=>q.val.2) := continuous_snd.comp continuous_subtype_val
  have valid (z : ℂ) : (z,u z)∈spinBranchAffineCurve S := spinBranchLocalSquareRoot_square hx curve z
  have side (q : SpinAffineSheet S) (hq : q∈U) : q.val.2=u q.val.1 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (q.property.trans (valid q.val.1).symm)).resolve_right hq.2
  have openU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have c : ContinuousAt (fun r : SpinAffineSheet S=> -u r.val.1) q := (hq.1.1.continuousAt.comp (f:=fun r : SpinAffineSheet S=>r.val.1) sx.continuousAt).neg
    exact (sx.continuousAt.eventually (op.mem_nhds hq.1)).and ((sy.continuousAt.ne_iff_eventually_ne c).mp hq.2)
  let inv := fun z : ℂ=>(⟨(z,u z),valid z⟩ : SpinAffineSheet S)
  let d : OpenPartialHomeomorph (SpinAffineSheet S) ℂ :=
    { toFun := fun q=>q.val.1
      invFun := inv
      source := U
      target := V
      map_source' := fun q h=>h.1
      map_target' := by
        intro z hz
        refine ⟨hz,?_⟩
        change u z≠ -u z
        intro eq
        apply hz.2
        linear_combination (norm := ring) eq/2
      left_inv' := fun q h=>Subtype.ext (Prod.ext rfl (side q h).symm)
      right_inv' := fun _ _=>rfl
      open_source := openU
      open_target := op
      continuousOn_toFun := sx.continuousOn
      continuousOn_invFun := fun z hz=>tendsto_subtype_rng.mpr (continuousAt_id.prodMk hz.1.continuousAt).continuousWithinAt }
  refine ⟨d,Prod.fst,fun _ _=>rfl,?_,?_⟩
  · intro q _
    exact ContinuousLinearMap.analyticAt (ContinuousLinearMap.fst ℂ ℂ ℂ) _
  · intro z hz
    exact analyticAt_id.prod hz.1

theorem spinAffineRegularChart_center (S : Finset ℂ) (q : SpinAffineSheet S) (hx : q.val.1∉S) :
    q∈(spinAffineRegularChart S q.val.1 q.val.2 hx q.property).chart.source := by
  let x := q.val.1
  let y := q.val.2
  have nz := (spinBranchPolynomial_ne_zero S x).mpr hx
  have non : y≠0 := by
    intro h
    apply nz
    rw [←(show y^2=spinBranchPolynomial S x from q.property),h]
    norm_num
  have eq := spinBranchLocalSquareRoot_point (y:=y) hx
  change (AnalyticAt ℂ (spinBranchLocalSquareRoot S x y) x ∧ spinBranchLocalSquareRoot S x y x≠0) ∧ y≠ -spinBranchLocalSquareRoot S x y x
  rw [eq]
  refine ⟨⟨spinBranchLocalSquareRoot_analytic hx,non⟩,?_⟩
  intro equal
  apply non
  linear_combination (norm := ring) equal/2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinAffineRegularChart
#print axioms TwoAxisHelicoid.Paper.spinAffineRegularChart_center

