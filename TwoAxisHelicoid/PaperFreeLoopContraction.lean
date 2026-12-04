import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Path.Homotopic.Quotient

/-- A homotopy of closed loops may move its base point. If the final loop
contracts with fixed endpoints, the initial loop also contracts with fixed endpoints. -/
theorem based_nullhomotopy_of_free_homotopy_to_null {Y : Type*} [TopologicalSpace Y]
    {p q : Y} (γ : Path p p) (κ : Path q q) (null : κ.Homotopic (Path.refl q))
    (F : C(unitInterval × unitInterval,Y))
    (start : ∀ t,F (0,t)=γ t) (finish : ∀ t,F (1,t)=κ t)
    (closed : ∀ u,F (u,0)=F (u,1)) : γ.Homotopic (Path.refl p) := by
  let h (i : unitInterval) : Path ((i,0) : unitInterval × unitInterval) (i,1) :=
    ⟨⟨fun t => (i,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let v (i : unitInterval) : Path ((0,i) : unitInterval × unitInterval) (1,i) :=
    ⟨⟨fun t => (t,i),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  let _ : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  have square := (SimplyConnectedSpace.paths_homotopic ((h 0).trans (v 1)) ((v 0).trans (h 1))).map F
  simp only [Path.map_trans] at square
  have e00 : p = F (0,0) := ((start 0).trans γ.source).symm
  have e01 : p = F (0,1) := ((start 1).trans γ.target).symm
  have e10 : q = F (1,0) := ((finish 0).trans κ.source).symm
  have e11 : q = F (1,1) := ((finish 1).trans κ.target).symm
  let w := ((v 0).map F.continuous).cast e00 e10
  have left : (((h 0).map F.continuous).cast e00 e01) = γ := Path.ext (funext start)
  have right : (((h 1).map F.continuous).cast e10 e11) = κ := Path.ext (funext finish)
  have edge : (((v 1).map F.continuous).cast e01 e11) = w := Path.ext (funext (fun u => (closed u).symm))
  have hom := square.pathCast e00 e11
  rw [Path.cast_trans _ _ e00 e01 e11,Path.cast_trans _ _ e00 e10 e11,left,right,edge] at hom
  change (γ.trans w).Homotopic (w.trans κ) at hom
  have he : (mk γ).trans (mk w) = mk w := by
    calc
      (mk γ).trans (mk w) = (mk w).trans (mk κ) := Path.Homotopic.Quotient.eq.mpr hom
      _ = mk w := by rw [Path.Homotopic.Quotient.eq.mpr null]; simp
  apply Path.Homotopic.Quotient.exact
  calc
    mk γ = ((mk γ).trans (mk w)).trans (mk w).symm := by simp
    _ = mk (Path.refl p) := by rw [he]; simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.based_nullhomotopy_of_free_homotopy_to_null
