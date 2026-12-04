import TwoAxisHelicoid.PaperSpinFinitePointMatching
import TwoAxisHelicoid.PaperSpinDiffeomorphismOrientation
import Mathlib.Order.Interval.Set.Infinite
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_open_surface_infinite (U:Set Y) (op:IsOpen U) (ne:U.Nonempty):U.Infinite:=by
  obtain ⟨p,pu⟩:=ne
  let c:=chartAt ℂ p
  have ps:p∈c.source:=mem_chart_source _ _
  have pt:=c.map_source ps
  have near:c.target ∩ c.symm ⁻¹' U∈𝓝 (c p):=inter_mem (c.open_target.mem_nhds pt)
    ((c.continuousAt_symm pt) (op.mem_nhds (by rw [c.left_inv ps];exact pu)))
  obtain ⟨r,rp,rb⟩:=Metric.mem_nhds_iff.mp near
  let f:=fun t:ℝ=>c.symm (c p+(t:ℂ))
  have mem (t:ℝ) (ht:t∈Ioo 0 r):c p+(t:ℂ)∈c.target ∩ c.symm ⁻¹' U:=by
    apply rb
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact ht.2
  have inj:InjOn f (Ioo 0 r):=by
    intro t ht s hs eq
    exact Complex.ofReal_injective (add_left_cancel (c.symm.injOn (mem t ht).1 (mem s hs).1 eq))
  exact ((Set.Ioo_infinite rp).image inj).mono (by rintro _ ⟨t,ht,rfl⟩;exact (mem t ht).2)

variable [T2Space Y] [IsManifold Cp ω Y] [ConnectedSpace Y]

omit [T2Space Y] in
theorem spin_fixed_germ_diffeomorphism_positive (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (p:Y)
    (fixed:(H:Y→Y)=ᶠ[𝓝 p] id):∀x,0<LinearMap.det (mfderiv Rp Rp H x).toLinearMap:=by
  rcases spinMark_orientation_constant H with plus|minus
  · exact plus
  · have base:=minus p
    have df:=fixed.mfderiv_eq (I:=Rp) (I':=Rp)
    rw [mfderiv_id] at df
    change LinearMap.det (mfderiv Rp Rp H p).toLinearMap<0 at base
    rw [df] at base
    change LinearMap.det (LinearMap.id (R:=ℝ) (M:=ℂ))<0 at base
    norm_num at base

/-- Compactly supported finite point matching can always be chosen positive,
even when the prescribed domain is the entire compact surface. -/
theorem spin_positive_finite_points_match {ι:Type*} (U:Set Y) (op:IsOpen U) (pre:IsPreconnected U)
    (P Q:ι→Y) (A:Finset ι) (injP:Set.InjOn P (A:Set ι)) (injQ:Set.InjOn Q (A:Set ι))
    (inP:∀ i∈A,P i∈U) (inQ:∀ i∈A,Q i∈U):
    ∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y),IsCompact K ∧ K⊆U ∧
      (∀x,0<LinearMap.det (mfderiv Rp Rp H x).toLinearMap) ∧
      (∀i∈A,H (P i)=Q i) ∧ ∀z∉K,H z=z := by
  classical
  let C:=A.image P ∪ A.image Q
  obtain ⟨p,_,fresh⟩:=(spin_open_surface_infinite (univ:Set Y) isOpen_univ univ_nonempty).exists_notMem_finset C
  let V:=U \ {p}
  have vo:IsOpen V:=op.sdiff isClosed_singleton
  have vc:IsPreconnected V:=spin_connected_domain_delete_point U op pre p
  have inP' (i) (hi:i∈A):P i∈V:=⟨inP i hi,fun h=>fresh (h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem P hi))⟩
  have inQ' (i) (hi:i∈A):Q i∈V:=⟨inQ i hi,fun h=>fresh (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem Q hi))⟩
  obtain ⟨H,K,kc,kv,matchH,off⟩:=spin_finite_points_match V vo vc P Q A injP injQ inP' inQ'
  have outside:p∉K:=fun pk=>(kv pk).2 rfl
  have eq:(H:Y→Y)=ᶠ[𝓝 p] id:=Filter.Eventually.mono (kc.isClosed.isOpen_compl.mem_nhds outside) (fun z hz=>off z hz)
  exact ⟨H,K,kc,fun _ k=>(kv k).1,spin_fixed_germ_diffeomorphism_positive H p eq,matchH,off⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_positive_finite_points_match
