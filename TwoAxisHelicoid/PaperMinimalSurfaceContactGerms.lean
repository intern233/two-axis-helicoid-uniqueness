import TwoAxisHelicoid.PaperRawRemovableMinimalGerm
import TwoAxisHelicoid.MinimalTangencyContactRigidity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff

private theorem minimal_germ_parameter_preserves_tangents {X:ℂ→Fin 3→ℝ} {b:ℂ}
    (data:∀ᶠ w in 𝓝 b,ContDiffAt ℝ 2 X w ∧ Injective (fderiv ℝ X w) ∧ coordinateMeanCurvature X w=0) :
    ∃ k:OpenPartialHomeomorph ℂ ℂ,b∈k.source ∧ ∀ᶠ t in 𝓝 (k b),
      let F:=X ∘ k.symm
      ((∀ j,HarmonicAt (fun w=>F w j) t) ∧ ConformalCoordinateDerivatives F t) ∧
      Injective (fderiv ℝ F t) ∧ (fderiv ℝ F t).range=(fderiv ℝ X (k.symm t)).range := by
  obtain ⟨hx,ix,_⟩:=data.self_of_nhds
  obtain ⟨k,src,_,sk,met,har,_⟩:=regular_minimal_chart_actual_complex_data hx ix (data.mono (fun _ h=>h.2.2))
  refine ⟨k,src,?_⟩
  filter_upwards [har.eventually,met,(k.tendsto_symm src).eventually data,
    sk.eventually (by norm_num)] with t hh hm orig ss
  obtain ⟨c,cp,fac⟩:=hm
  obtain ⟨equ,perp,inj⟩:=conformal_immersion_of_metric_factor _ cp fac
  refine ⟨⟨fun j=>hh.comp_CLM (ContinuousLinearMap.proj j),(conformalCoordinateDerivatives_iff_dot
    (hh.1.differentiableAt two_ne_zero)).mpr ⟨equ,perp⟩⟩,inj,?_⟩
  apply Submodule.eq_of_le_of_finrank_eq _ ((LinearMap.finrank_range_of_inj inj).trans (LinearMap.finrank_range_of_inj orig.2.1).symm)
  change (fderiv ℝ (X ∘ k.symm) t).range≤_
  rw [fderiv_comp t (orig.1.differentiableAt two_ne_zero) (ss.differentiableAt two_ne_zero)]
  rintro _ ⟨v,rfl⟩
  exact ⟨fderiv ℝ k.symm t v,rfl⟩

/-- Two genuine smooth minimal disks in arbitrary regular parameters have
the same spatial germ if all nearby physical contacts are tangencies. -/
theorem classical_minimal_disks_tangent_contacts_equal_germ {X Y:ℂ→Fin 3→ℝ} {b c:ℂ}
    (dx:∀ᶠ w in 𝓝 b,ContDiffAt ℝ 2 X w ∧ Injective (fderiv ℝ X w) ∧ coordinateMeanCurvature X w=0)
    (dy:∀ᶠ w in 𝓝 c,ContDiffAt ℝ 2 Y w ∧ Injective (fderiv ℝ Y w) ∧ coordinateMeanCurvature Y w=0)
    (meet:X b=Y c) (tangent:∀ᶠ z in 𝓝 b ×ˢ 𝓝 c,X z.1=Y z.2 →
      (fderiv ℝ X z.1).range=(fderiv ℝ Y z.2).range) :
    Filter.map X (𝓝 b)=Filter.map Y (𝓝 c) := by
  obtain ⟨k,ks,kdata⟩:=minimal_germ_parameter_preserves_tangents dx
  obtain ⟨j,js,jdata⟩:=minimal_germ_parameter_preserves_tangents dy
  let F:=X ∘ k.symm
  let G:=Y ∘ j.symm
  have fg:F (k b)=G (j c):=by simp only [F,G,Function.comp_apply,k.left_inv ks,j.left_inv js,meet]
  obtain ⟨U,un,V,vn,contacts⟩:=Filter.mem_prod_iff.mp tangent
  have tU:=((k.tendsto_symm ks).eventually un).and kdata
  have tV:=((j.tendsto_symm js).eventually vn).and jdata
  have cnt (z w:ℂ) (hz:k.symm z∈U) (hw:j.symm w∈V)
      (ez:(fderiv ℝ F z).range=(fderiv ℝ X (k.symm z)).range)
      (ew:(fderiv ℝ G w).range=(fderiv ℝ Y (j.symm w)).range) (eq:F z=G w):
      (fderiv ℝ F z).range=(fderiv ℝ G w).range:=ez.trans ((@contacts (k.symm z,j.symm w) ⟨hz,hw⟩ eq).trans ew.symm)
  have tg:=cnt (k b) (j c) tU.self_of_nhds.1 tV.self_of_nhds.1
    kdata.self_of_nhds.2.2 jdata.self_of_nhds.2.2 fg
  have fx:=kdata.mono (fun _ h=>h.1)
  have gy:=jdata.mono (fun _ h=>h.1)
  have ix:=kdata.self_of_nhds.2.1
  have iy:=jdata.self_of_nhds.2.1
  have eqfilter:Filter.map F (𝓝 (k b))=Filter.map G (𝓝 (j c)):=by
    apply le_antisymm
    · intro B hb
      have h: G ⁻¹' B∈𝓝 (j c):=hb
      have inc:=minimal_all_contacts_tangent_germs_coincide fx gy ix iy fg tg h tV
        (tU.mono (fun z hz w hw eq=>cnt z w hz.1 hw.1 hz.2.2.2 hw.2.2.2 eq))
      exact inc.mono (fun t ⟨w,hw,eq⟩=>(show G w=F t from eq) ▸ (show G w∈B from hw))
    · intro B hb
      have h: F ⁻¹' B∈𝓝 (k b):=hb
      have inc:=minimal_all_contacts_tangent_germs_coincide gy fx iy ix fg.symm tg.symm h tU
        (tV.mono (fun w hw z hz eq=>(cnt z w hz.1 hw.1 hz.2.2.2 hw.2.2.2 eq.symm).symm))
      exact inc.mono (fun t ⟨z,hz,eq⟩=>(show F z=G t from eq) ▸ (show F z∈B from hz))
  change Filter.map (X ∘ k.symm) _=Filter.map (Y ∘ j.symm) _ at eqfilter
  simpa only [←Filter.map_map,k.symm_map_nhds_eq ks,j.symm_map_nhds_eq js] using eqfilter

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.classical_minimal_disks_tangent_contacts_equal_germ
