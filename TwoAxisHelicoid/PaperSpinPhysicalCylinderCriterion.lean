import TwoAxisHelicoid.PaperSpinPhysicalSaddlePatchTypes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] {A:Set Y} {C:Set Z} {I:Type} {d:ℝ}

theorem spinPhysicalCirclePatch_of_parameter (H:A ≃ₜ SpinSaddleCylinders I d ⊕ C) (i:I) (θ:ℝ) (t:Icc (-d) d) (F:Y→ℝ×ℝ) (G:ℝ×ℝ→Y)
    (realize:∀(r:ℝ)(e:Icc (-d) d),(H.symm (Sum.inl (⟨i,(r:OrientationCircle)⟩,e))).1=G (r,e.1))
    (read:∀ᶠ r in 𝓝 θ,∀e:Icc (-d) d,F (G (r,e.1))=(r,e.1))
    (sf:ContMDiffAt Rp RR ∞ F (G (θ,t.1))) (sg:ContMDiffAt RR Rp ∞ G (θ,t.1)) :
    SpinPhysicalCirclePatch A C d I H (H.symm (Sum.inl (⟨i,(θ:OrientationCircle)⟩,t))) := by
  let x:=H.symm (Sum.inl (⟨i,(θ:OrientationCircle)⟩,t))
  have xx:x.1=G (θ,t.1):=realize θ t
  refine ⟨i,θ,t,F,G,H.apply_symm_apply _,?_,xx ▸ sf,sg,?_⟩
  · exact (congrArg F xx).trans (read.self_of_nhds t)
  · let P (b:SpinSaddleCylinders I d ⊕ C):=∃ (r:ℝ) (e:Icc (-d) d),b=Sum.inl (⟨i,(r:OrientationCircle)⟩,e) ∧ F (H.symm b).1=(r,e.1) ∧ G (r,e.1)=(H.symm b).1
    have lifted:∀ᶠ q in 𝓝 (θ:OrientationCircle),∃r:ℝ,(r:OrientationCircle)=q ∧ ∀e:Icc (-d) d,F (G (r,e.1))=(r,e.1):=by
      obtain ⟨V,hV,op,mem⟩:=_root_.mem_nhds_iff.mp read
      have ico:IsOpenMap ((↑):ℝ→OrientationCircle):=QuotientAddGroup.isOpenMap_coe
      filter_upwards [(ico V op).mem_nhds (mem_image_of_mem _ mem)] with q hq
      obtain ⟨r,hr,eq⟩:=hq
      exact ⟨r,eq,hV hr⟩
    have Gc:∀ᶠ b in 𝓝 (Sum.inl (⟨i,(θ:OrientationCircle)⟩,t):SpinSaddleCylinders I d ⊕ C),P b := by
      rw [nhds_inl,eventually_map]
      have Gs:∀ᶠ z in 𝓝 (⟨i,(θ:OrientationCircle)⟩:Σ _:I,OrientationCircle),∀e:Icc (-d) d,P (Sum.inl (z,e)):=by
        rw [Sigma.nhds_mk,eventually_map]
        filter_upwards [lifted] with u hu
        obtain ⟨r,rfl,hr⟩:=hu
        intro e
        exact ⟨r,e,rfl,(congrArg F (realize r e)).trans (hr e),(realize r e).symm⟩
      filter_upwards [continuous_fst.continuousAt.eventually Gs] with b hb
      exact hb b.2
    have gx:∀ᶠ y in 𝓝 x,P (H y):=H.continuous.continuousAt.eventually (show ∀ᶠ b in 𝓝 (H x),P b from (H.apply_symm_apply _ : H x=_) ▸ Gc)
    filter_upwards [gx] with y hy
    obtain ⟨r,e,h1,h2,h3⟩:=hy
    exact ⟨r,e,h1,by simpa only [H.symm_apply_apply] using h2,by simpa only [H.symm_apply_apply] using h3⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPhysicalCirclePatch_of_parameter
