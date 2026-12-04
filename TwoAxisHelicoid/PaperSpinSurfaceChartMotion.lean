import TwoAxisHelicoid.PaperSpinCompactPlanarRotation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_extend_chart_diffeomorphism (a:Y) (D:ℂ ≃ₘ^∞⟮P,P⟯ ℂ) (K:Set ℂ) (ck:IsCompact K)
    (sub:K⊆(chartAt ℂ a).target) (fixed:∀z,z∉K→D z=z):
    ∃F:Y ≃ₘ^∞⟮P,P⟯ Y,(∀y,y∈(chartAt ℂ a).source→F y=(chartAt ℂ a).symm (D ((chartAt ℂ a) y))) ∧
      ∀y,y∉(chartAt ℂ a).symm '' K→F y=y:=by
  classical
  let c:=chartAt ℂ a
  let L:=c.symm '' K
  have cl:IsClosed L:=(ck.image_of_continuousOn (c.continuousOn_symm.mono sub)).isClosed
  let T (d:ℂ ≃ₘ^∞⟮P,P⟯ ℂ) (y:Y):=if y∈c.source then c.symm (d (c y)) else y
  have invFix (z:ℂ) (hz:z∉K):D.symm z=z:=D.injective ((D.apply_symm_apply z).trans (fixed z hz).symm)
  have remains (d:ℂ ≃ₘ^∞⟮P,P⟯ ℂ) (fi:∀z,z∉K→d z=z) {z:ℂ} (hz:z∈c.target):d z∈c.target:=by
    by_cases dz:d z∈K
    · exact sub dz
    · have eq:d z=z:=d.injective (fi (d z) dz)
      rw [eq];exact hz
  have still (d:ℂ ≃ₘ^∞⟮P,P⟯ ℂ) (fi:∀z,z∉K→d z=z) {y:Y} (out:y∉L):T d y=y:=by
    by_cases ys:y∈c.source
    · have nz:c y∉K:=fun h=>out ⟨c y,h,c.left_inv ys⟩
      simp [T,ys,fi _ nz,c.left_inv ys]
    · simp [T,ys]
  have smooth (d:ℂ ≃ₘ^∞⟮P,P⟯ ℂ) (fi:∀z,z∉K→d z=z):ContMDiff P P ∞ (T d):=by
    intro y
    by_cases ys:y∈c.source
    · have reg:ContMDiffAt P P ∞ (fun w=>c.symm (d (c w))) y:=(smoothSurfaceChartInverse_at a (remains d fi (c.map_source ys))).comp y
          (d.contMDiff.contMDiffAt.comp y (smoothSurfaceChart_at a ys))
      apply reg.congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds ys] with w hw
      simp [T,hw]
    · have out:y∉L:=by rintro ⟨z,hz,rfl⟩;exact ys (c.map_target (sub hz))
      apply (contMDiffAt_id (I:=P)).congr_of_eventuallyEq
      filter_upwards [cl.isOpen_compl.mem_nhds out] with w hw
      exact still d fi hw
  have inv (d:ℂ ≃ₘ^∞⟮P,P⟯ ℂ) (fi:∀z,z∉K→d z=z) (y:Y):T d.symm (T d y)=y:=by
    by_cases ys:y∈c.source
    · have hz:=remains d fi (c.map_source ys)
      simp only [T,ite_eq_left ys,ite_eq_left (c.map_target hz),c.right_inv hz,d.symm_apply_apply,c.left_inv ys]
    · simp [T,ys]
  let F:Y ≃ₘ^∞⟮P,P⟯ Y:=
    {toFun:=T D,invFun:=T D.symm,left_inv:=inv D fixed,right_inv:=inv D.symm invFix,
     contMDiff_toFun:=smooth D fixed,contMDiff_invFun:=smooth D.symm invFix}
  exact ⟨F,fun y hy=>ite_eq_left hy,fun _ hy=>still D fixed hy⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_extend_chart_diffeomorphism
