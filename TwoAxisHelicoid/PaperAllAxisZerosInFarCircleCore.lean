import TwoAxisHelicoid.PaperWindingOneCircleBoundsFullCore
import TwoAxisHelicoid.PuncturedChartNeighborhood
import Mathlib.Geometry.Manifold.ChartedSpace
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology Manifold
noncomputable section

/-- Uniform physical-radius version. The finitely many intersections
with the projection axis all lie on the compact side of every far
one-turn graph. The end is only topologically compactified. -/
theorem bounded_axis_zeros_inside_every_far_winding_circle {N:Type*}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
    (o:N) (Z:{p:N // p≠o}→ℂ) (cont:Continuous Z) (finite:({q | Z q=0}:Set _).Finite) :
    ∃ R:ℝ,0≤R ∧ ∀ r:ℝ,R<r →
      ∀ δ:C(sphere (0:ℂ) 1,{p:N // p≠o}),(∀ w,Z (δ w)=r • w.val) →
      ∃ K:Set {p:N // p≠o}, IsCompact K ∧ (∀ p,Z p=0 → p∈interior K) ∧
        frontier K⊆range δ := by
  classical
  let A:=Subtype.val '' {q | Z q=0}
  have finA : A.Finite := finite.image _
  have away : o∉A := by rintro ⟨p,_,eq⟩;exact p.property eq
  let e:=(chartAt ℂ o).restr Aᶜ
  have home : o∈e.source := by
    change o∈(chartAt ℂ o).source ∩ interior Aᶜ
    rw [finA.isClosed.isOpen_compl.interior_eq]
    exact ⟨mem_chart_source _ _,away⟩
  obtain ⟨V,H,vop,ov,sub,_⟩:=centered_euclidean_chart_neighborhood e home
  let j:=fun z:ℂ => (H z).val
  have ej : IsOpenEmbedding j := vop.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  have same : range j=V := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩;exact (H w).property
    · intro h;exact ⟨H.symm ⟨z,h⟩,congrArg Subtype.val (H.apply_symm_apply ⟨z,h⟩)⟩
  have miss (p:{p:N // p≠o}) (pr:p.val∈range j) : Z p≠0 := by
    rw [same] at pr
    have pp:=sub pr
    change p.val∈(chartAt ℂ o).source ∩ interior Aᶜ at pp
    intro zero
    exact interior_subset pp.2 ⟨p,zero,rfl⟩
  let C:Set {q:N // q≠o}:=Subtype.val ⁻¹' Vᶜ
  have ck : IsCompact C:=compact_lift_away_from_point vop.isClosed_compl.isCompact (not_not.mpr ov)
  obtain ⟨B,cap⟩:=ck.bddAbove_image cont.norm.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro r far δ circle
  have rp : 0<r := (le_max_left _ _).trans_lt far
  have dz (w:sphere (0:ℂ) 1) : (δ w).val∈range j := by
    rw [same]
    by_contra out
    have b:=cap (mem_image_of_mem (fun p => ‖Z p‖) (show δ w∈C from out))
    have ss:=mem_sphere_zero_iff_norm.mp w.property
    rw [circle,norm_smul,Real.norm_of_nonneg rp.le,ss,mul_one] at b
    exact ((le_max_right _ _).trans_lt far).not_ge b
  let lift:=fun w:sphere (0:ℂ) 1 => (⟨(δ w).val,dz w⟩:range j)
  have cl : Continuous lift := (continuous_subtype_val.comp δ.continuous).subtype_mk _
  let γ:=ej.isEmbedding.toHomeomorph.symm ∘ lift
  have ch : Continuous γ:=ej.isEmbedding.toHomeomorph.symm.continuous.comp cl
  have eq (w:sphere (0:ℂ) 1) : j (γ w)=(δ w).val :=
    congrArg Subtype.val (ej.isEmbedding.toHomeomorph.apply_symm_apply (lift w))
  have ei : IsEmbedding γ := by
    apply (ch.isClosedEmbedding ?_).isEmbedding
    intro a b h
    have dab : δ a=δ b:=Subtype.ext ((eq a).symm.trans ((congrArg j h).trans (eq b)))
    have diff:=congrArg Z dab
    rw [circle,circle] at diff
    exact Subtype.ext ((smul_right_injective ℂ rp.ne') diff)
  have away' (w:sphere (0:ℂ) 1) : j (γ w)≠o := (eq w) ▸ (δ w).property
  obtain ⟨K,kc,filled,edge⟩ := physical_winding_one_circle_bounds_full_core j ej Z cont miss γ ei
    away' rp (fun w => (congrArg Z (Subtype.ext (eq w))).trans (circle w))
  refine ⟨K,kc,fun p hp => filled p (fun within => miss p within hp),?_⟩
  intro p hk
  obtain ⟨w,h⟩:=edge _ hk
  exact ⟨w,Subtype.ext ((eq w).symm.trans h)⟩
end
end TwoAxisHelicoid.Paper
