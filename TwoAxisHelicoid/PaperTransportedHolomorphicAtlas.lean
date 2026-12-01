import Mathlib.Analysis.Complex.Basic
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ChartedSpaceHomeomorph

/-! Transport of a genuine complex analytic atlas through a homeomorphism.
Both directions are proved holomorphic for the transported atlas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter OpenPartialHomeomorph
open scoped Topology ContDiff Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ V H)
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [IsManifold I ω M]

omit [IsManifold I ω M] in
theorem transportedAtlas_symm_holomorphic (G : M ≃ₜ N) :
    let _ := (G.chartedSpace : ChartedSpace H N)
    ContMDiff I I ω G.symm := by
  let _ := (G.chartedSpace : ChartedSpace H N)
  dsimp only []
  let g := G.surjective.hasRightInverse.choose
  have hg : Function.RightInverse g G := G.surjective.hasRightInverse.choose_spec
  intro q
  let A := G.isLocalHomeomorph.localInverseAt (g q)
  have hchart : chartAt H q=A.trans (chartAt H (g q)) := rfl
  have hA : ⇑A.symm=G := IsLocalHomeomorph.localInverseAt_symm G.isLocalHomeomorph (g q)
  have hq : q∈A.source := by
    rw [← hg q]
    exact G.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hAg : A q=g q := by
    apply G.injective
    rw [hg]
    exact G.isLocalHomeomorph.apply_localInverseAt_of_mem hq
  have hfun : (G.symm ∘ (chartAt H q).symm)=(chartAt H (g q)).symm := by
    funext v
    rw [hchart,trans_symm_eq_symm_trans_symm]
    simp only [Function.comp_apply,trans_apply,hA,G.symm_apply_apply]
  have hval : chartAt H q q=chartAt H (g q) (g q) := by rw [hchart,trans_apply,hAg]
  have he : (G.symm ∘ (extChartAt I q).symm)=(extChartAt I (g q)).symm := by
    funext v
    change G.symm ((chartAt H q).symm (I.symm v))=(chartAt H (g q)).symm (I.symm v)
    exact congrFun hfun (I.symm v)
  have hev : extChartAt I q q=extChartAt I (g q) (g q) := congrArg I hval
  rw [contMDiffAt_iff_source,he,hev]
  exact contMDiffWithinAt_extChartAt_symm_range_self (g q)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.transportedAtlas_symm_holomorphic
