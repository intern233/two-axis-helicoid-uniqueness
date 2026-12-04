import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex

/-- A single inverse square-root branch on the closed time disk product. It extends
to the full outer circle, which is needed for compact transition estimates. -/
theorem spin_closed_box_normalizer {l u r:ℝ} (hu:l≤u) (hr:0≤r)
    (c:C(Icc l u × closedBall (0:ℂ) r,ℂ)) (hn:∀ x,c x≠0) :
    ∃ a:C(Icc l u × closedBall (0:ℂ) r,ℂ), ∀ x,(a x)^2*c x=1 := by
  let P := Icc l u × closedBall (0:ℂ) r
  let : ContractibleSpace (Icc l u) := (convex_Icc l u).contractibleSpace ⟨l,left_mem_Icc.mpr hu⟩
  let : ContractibleSpace (closedBall (0:ℂ) r) :=
    (convex_closedBall (0:ℂ) r).contractibleSpace ⟨0,mem_closedBall_self hr⟩
  let : LocallyPathConnectedSpace (Icc l u) := (convex_Icc l u).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (closedBall (0:ℂ) r) := (convex_closedBall (0:ℂ) r).locallyPathConnectedSpace
  have hsc : IsSimplyConnected (univ : Set P) :=
    (Homeomorph.Set.univ P).toHomotopyEquiv.simplyConnectedSpace
  have hc : Continuous (fun x=> (c x)⁻¹) := c.continuous.inv₀ hn
  have hn' : (0:ℂ) ∉ (fun x=> (c x)⁻¹) '' univ := by
    rintro ⟨x,_,hx⟩
    exact inv_ne_zero (hn x) hx
  obtain ⟨a,ha,H⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ hc.continuousOn hn' (n:=2) (by decide)
  refine ⟨⟨a,continuousOn_univ.mp ha⟩,fun x=>?_⟩
  change a x ^ 2 * c x=1
  rw [H,inv_mul_cancel₀ (hn x)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_closed_box_normalizer
