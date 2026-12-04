import TwoAxisHelicoid.PaperSpinDiskCoordinateCorrection
import TwoAxisHelicoid.PaperSpinFiniteDisjointDiskActions
import TwoAxisHelicoid.PaperSpinPositiveFinitePointMatching
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable {ι:Type*} [Fintype ι]

theorem spin_finite_disk_center_germs (U:Set Y) (op:IsOpen U) (conn:IsPreconnected U)
    (c d:ι→SpinParamDisk Y)
    (insideC:∀i,(c i).disk (c i).radius⊆U) (insideD:∀i,(d i).disk (d i).radius⊆U)
    (disC:∀i j,i≠j→Disjoint ((c i).disk (c i).radius) ((c j).disk (c j).radius))
    (disD:∀i j,i≠j→Disjoint ((d i).disk (d i).radius) ((d j).disk (d j).radius)):
    ∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y),IsCompact K ∧ K⊆U ∧
      (∀i,∀ᶠ z in 𝓝 (0:ℂ),H ((c i).chart.symm z)=(d i).chart.symm z) ∧ ∀x∉K,H x=x:=by
  classical
  let points (D:ι→SpinParamDisk Y):ι→Y:=fun i=>(D i).center
  have inj (D:ι→SpinParamDisk Y) (dis:∀i j,i≠j→Disjoint ((D i).disk (D i).radius) ((D j).disk (D j).radius)):Injective (points D):=by
    intro i j eq
    by_contra diff
    have di:points D i∈(D i).disk (D i).radius:=(D i).in_disk (D i).radius_pos.le
    have dj:points D j∈(D j).disk (D j).radius:=(D j).in_disk (D j).radius_pos.le
    exact Set.disjoint_left.mp (dis i j diff) di (eq ▸ dj)
  obtain ⟨M,K,kc,ku,ori,matched,offM⟩:=spin_positive_finite_points_match U op conn (points c) (points d) Finset.univ
    (inj c disC).injOn (inj d disD).injOn (fun i _=>insideC i ((c i).in_disk (c i).radius_pos.le))
    (fun i _=>insideD i ((d i).in_disk (d i).radius_pos.le))
  have match0 (i):M (c i).center=(d i).center:=matched i (Finset.mem_univ _)
  choose F germ fixed using fun i=>(c i).align_germ (d i) M (match0 i) (ori _)
  let S:=fun i=>(d i).disk (d i).radius
  obtain ⟨J,onJ,offJ⟩:=spin_disjoint_actions_glue Finset.univ S (fun i _ j _=>disD i j) F (fun i _=>fixed i)
  let L:=⋃i,S i
  have lc:IsCompact L:=isCompact_iUnion (fun i=>(d i).disk_compact le_rfl)
  have lu:L⊆U:=iUnion_subset insideD
  refine ⟨M.trans J,K∪L,kc.union lc,union_subset ku lu,?_,?_⟩
  · intro i
    have cM:ContinuousAt ((M:Y→Y) ∘ (c i).chart.symm) 0:=
      M.continuous.continuousAt.comp ((c i).chart.toOpenPartialHomeomorph.continuousAt_symm (c i).zero_target)
    have toM:S i∈𝓝 (M ((c i).chart.symm 0)):=by change S i∈𝓝 (M (c i).center);rw [match0];exact (d i).disk_mem_nhds
    filter_upwards [germ i,cM toM] with z good contain
    exact (onJ i (Finset.mem_univ _) _ contain).trans good
  · intro x outside
    have noL:x∉L:=fun l=>outside (Or.inr l)
    exact (congrArg J (offM x (fun k=>outside (Or.inl k)))).trans
      (offJ x (fun i _ si=>noL (mem_iUnion.mpr ⟨i,si⟩)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_finite_disk_center_germs
