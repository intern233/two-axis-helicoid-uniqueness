import TwoAxisHelicoid.PaperLipschitzLiftsOfConvergentTrueMaterialChartsGiveOpenParametersForTheSameLocallyUniformGeodesicPlaneLimit
import TwoAxisHelicoid.OpenSubsetCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Invariance of domain in charts gives an actual open embedding into
an arbitrary complex-charted surface for any continuous injective map
defined on a plane domain. -/
theorem a_continuous_injective_map_from_any_open_plane_domain_into_any_complex_charted_surface_is_an_open_embedding
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{D:Set ℂ}(op:IsOpen D)
    (f:D→M)(cont:Continuous f)(inj:Injective f):IsOpenEmbedding f:=by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap cont inj
  intro O oo
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,zo,rfl⟩
  let e:=chartAt ℂ (f z)
  let A:=O ∩ f ⁻¹' e.source
  let V: Set ℂ := Subtype.val '' A
  have av:IsOpen V:=op.isOpenMap_subtype_val _ (oo.inter (e.open_source.preimage cont))
  have za:z∈A:=⟨zo,mem_chart_source ℂ _⟩
  obtain ⟨r,rp,inside⟩:=Metric.isOpen_iff.mp av (z:ℂ) ⟨z,za,rfl⟩
  let B:=ball (0:ℂ) r
  have within(w:B):(z:ℂ)+w.val∈V:=inside (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left];exact mem_ball_zero_iff.mp w.property)
  let g:B→D:=fun w=>⟨(z:ℂ)+w.val,by obtain ⟨j,_,eq⟩:=within w;exact eq ▸ j.property⟩
  have gm(w:B):g w∈A:=by obtain ⟨j,jm,eq⟩:=within w;exact (show j=g w from Subtype.ext eq) ▸ jm
  have cg:Continuous g:=Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  let k:=fun w:B=>e (f (g w))
  have ck:Continuous k:=e.continuousOn.comp_continuous (cont.comp cg) (fun w=>(gm w).2)
  have ik:Injective k:=by
    intro u v eq
    have gg:=inj (e.injOn (gm u).2 (gm v).2 eq)
    exact Subtype.ext (add_left_cancel (show (z:ℂ)+u.val=(z:ℂ)+v.val from congrArg Subtype.val gg))
  let E:B≃ₜℂ:=(cm1OpenDiskHomeomorphUnitBall rp).trans cm1BallHomeomorphComplex
  have oe:=a_continuous_injection_of_the_complex_plane_is_an_open_embedding (k ∘ E.symm) (ck.comp E.symm.continuous) (ik.comp E.symm.injective)
  have ek:k=(k ∘ E.symm) ∘ E:=funext (fun w=>congrArg k (E.symm_apply_apply w).symm)
  have ok:IsOpenEmbedding k:=ek ▸ oe.comp E.isOpenEmbedding
  let W:=e.source ∩ e ⁻¹' range k
  have wop:IsOpen W:=e.isOpen_inter_preimage ok.isOpen_range
  have z0:g ⟨0,mem_ball_self rp⟩=z:=Subtype.ext (add_zero _)
  have fz:f z∈W:=⟨za.2,⟨⟨0,mem_ball_self rp⟩,by change e (f (g _))=e (f z);rw [z0]⟩⟩
  apply mem_of_superset (wop.mem_nhds fz)
  rintro y ⟨ys,w,wy⟩
  exact ⟨g w,(gm w).1,e.injOn (gm w).2 ys wy⟩

/-- The projection itself is the chart on the whole image of a material
section. Its inverse is the original section on the prescribed domain. -/
theorem every_continuous_material_right_inverse_on_a_nonempty_open_plane_domain_is_an_open_chart_for_the_original_projection_on_its_entire_image
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{D:Set ℂ}(op:IsOpen D)(ne:D.Nonempty)
    (P:M→ℂ)(f:D→M)(cont:Continuous f)(sec:∀z:D,P (f z)=z.val):
    IsOpenEmbedding f ∧ ∃e:OpenPartialHomeomorph M ℂ,e.source=range f ∧ e.target=D ∧
      EqOn P e e.source ∧ ∀z:D,e.symm z=f z := by
  have inj:Injective f:=fun x y eq=>Subtype.ext ((sec x).symm.trans ((congrArg P eq).trans (sec y)))
  have emb:=a_continuous_injective_map_from_any_open_plane_domain_into_any_complex_charted_surface_is_an_open_embedding op f cont inj
  let E:D≃ₜrange f:=emb.isEmbedding.toHomeomorph
  obtain ⟨e,src,tgt,values⟩:=open_coordinate_of_subsets emb.isOpen_range op ⟨E ⟨ne.choose,ne.choose_spec⟩⟩ E.symm
  have atf(z:D):e (f z)=z.val:=by
    have eq:=values (E z)
    rw [Homeomorph.symm_apply_apply] at eq
    exact eq
  refine ⟨emb,e,src,tgt,?_,?_⟩
  · intro y hy
    rw [src] at hy
    obtain ⟨z,rfl⟩:=hy
    exact (sec z).trans (atf z).symm
  · intro z
    rw [←atf z]
    exact e.left_inv (src ▸ ⟨z,rfl⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_material_right_inverse_on_a_nonempty_open_plane_domain_is_an_open_chart_for_the_original_projection_on_its_entire_image
