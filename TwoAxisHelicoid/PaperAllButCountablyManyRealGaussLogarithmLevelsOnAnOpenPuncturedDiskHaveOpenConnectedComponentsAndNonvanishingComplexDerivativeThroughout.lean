import TwoAxisHelicoid.PaperOneFinitelyPartitionedRegularLevelOfAPuncturedHolomorphicHeightGivesMeromorphicExtension
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.Univalent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex TopologicalSpace
open scoped Topology
theorem all_but_countably_many_real_levels_of_a_nonconstant_holomorphic_function_on_a_punctured_disk_have_open_connected_components_and_genuine_nonzero_complex_derivative
    {t:ℝ}(tp:0<t)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (non:∃p q:{z:ℂ|0<‖z‖ ∧ ‖z‖<t},(F p).re≠(F q).re):
    let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
    let h:=fun z:Ω=>(F z).re
    ∃B:Set ℝ,B.Countable ∧ ∀c∉B,∀p:h ⁻¹' {c},
      IsOpen (connectedComponent p) ∧ deriv F p.val.val≠0:=by
  classical
  intro Ω h
  let v:=fun z:Ω=>(F z).im
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let _ : PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp (complex_open_annulus_isPreconnected (le_refl (0:ℝ)))
  let _ : Nonempty Ω:=by
    let a:ℝ:=t/2
    have pos:0<a:=by dsimp [a];linarith
    refine ⟨⟨(a:ℂ),?_⟩⟩
    simp only [Ω,mem_ofPred_eq,norm_real,Real.norm_eq_abs,abs_of_pos pos]
    dsimp [a];constructor <;> linarith
  let e:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:Ω→ℂ)
  have coords:HasSignedHolomorphicHeightCharts h v:=by
    intro p
    refine ⟨e,1,mem_univ p,Or.inl rfl,?_⟩
    have eql:(intrinsicComplexHeightPair h v 1) ∘ e.symm=ᶠ[𝓝 (p:ℂ)]F:=by
      filter_upwards [op.mem_nhds p.property] with w hw
      have back:(e.symm w:ℂ)=w:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (Subtype.val:Ω→ℂ) ⟨⟨w,hw⟩,rfl⟩
      change (((F (e.symm w)).re:ℝ):ℂ)+I*(((1:ℝ)*(F (e.symm w)).im:ℝ):ℂ)=F w
      rw [back,one_mul,mul_comm I,re_add_im]
    exact (an p p.property).congr eql.symm
  obtain ⟨B,count,reg⟩:=coords.countable_critical_values non
  refine ⟨B,count,?_⟩
  intro c cb p
  have chart(q:h ⁻¹' {c}):∃ e:OpenPartialHomeomorph (h ⁻¹' {c}) ℝ, q∈e.source:=by
    obtain ⟨e,es,_⟩:=pair_coordinates_restrict_to_level h v q (reg c cb q.val q.property)
    exact ⟨e,es⟩
  refine ⟨(regular_component_locally_path_connected p (fun z _=>chart z)).1,?_⟩
  obtain ⟨e,es,eq⟩:=reg c cb p.val p.property p.val (mem_singleton _)
  let U: Set ℂ:=Subtype.val '' e.source
  have uOpen:IsOpen U:=op.isOpenEmbedding_subtypeVal.isOpenMap _ e.open_source
  refine Complex.deriv_ne_zero_of_analyticAt_of_injOn (an p.val.val p.val.property) (uOpen.mem_nhds ⟨p.val,es,rfl⟩) ?_
  rintro _ ⟨z,zs,rfl⟩ _ ⟨w,ws,rfl⟩ same
  have eqp:(h z,v z)=(h w,v w):=Prod.ext (congrArg re same) (congrArg im same)
  have ep:e z=e w:=by simpa only [←eq] using eqp
  exact congrArg Subtype.val (e.injOn zs ws ep)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_but_countably_many_real_levels_of_a_nonconstant_holomorphic_function_on_a_punctured_disk_have_open_connected_components_and_genuine_nonzero_complex_derivative
