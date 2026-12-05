import TwoAxisHelicoid.PaperNoActualPhysicalGraphOnAnArbitraryTranslatedEmbeddedHarmonicDiskWithOnlyOneOrderedHeightJetCanHaveEvenOneFiniteRecurrentConjugateValueOnItsMarkedTurns
import TwoAxisHelicoid.PaperOpenPhysicalSheetFlux
import TwoAxisHelicoid.PaperTheExactConormalEquationsOnAnUnwrappedMinimalGraphControlTheEntireDifferentialOfOnePhysicalConjugateByTheHeightGradientInEveryDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology RealInnerProductSpace ContDiff
theorem a_genuine_logarithmic_graph_in_any_embedded_harmonic_disk_transfers_the_full_relative_height_gradient_bound_to_its_single_physical_conjugate_with_no_additional_continuity_assumption
    {n:E3}(unit:‖n‖=1)(Z:ℂ→E3)(Y:C(ℂ,E3))(φ:E3→ℝ)(F:ℂ→ℂ){R K:ℝ}(rp:0<R)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (af:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=innerSL ℝ n (Z w) ∧ (F w).im=φ (Z w))
    (land:∀t,Y t∈range (fun w:complexUnitDisk=>Z (w:ℂ))){U:Set ℂ}(op:IsOpen U)(conn:IsPreconnected U):
    let h:ℂ→ℝ:=fun z=>innerSL ℝ n (Y z)
    let v:=φ∘Y
    (∀z∈U,concentrationPlaneProjection unit (Y z)=Complex.exp z*(R:ℂ) ∧ ContDiffAt ℝ ∞ h z ∧ ∀b:ℂ,|fderiv ℝ h z b|≤K*h z*‖b‖) →
    Continuous v ∧ ∀z∈U,DifferentiableAt ℝ v z ∧ ∀d:ℂ,|fderiv ℝ v z d|≤K*h z*‖d‖:=by
  intro h v all
  choose G hG using land
  have source:Continuous G:=emb.continuous_iff.mpr ((show (fun w:complexUnitDisk=>Z (w:ℂ))∘G=Y from funext hG) ▸ Y.continuous)
  have cf:Continuous (fun w:complexUnitDisk=>F (w:ℂ)):=continuousOn_iff_continuous_domRestrict.mp af.continuousOn
  have cφ:Continuous v:=by
    have f: v=Complex.im∘(fun w:complexUnitDisk=>F (w:ℂ))∘G:=funext (fun q=>by change φ (Y q)=(F (G q)).im;rw [(rep _ (G q).property).2,show Z (G q)=Y q from hG q])
    exact f ▸ Complex.continuous_im.comp (cf.comp source)
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
  have graph(z:ℂ)(hz:z∈U):Y z=concentrationPlaneInclusion unit (Complex.exp z*(R:ℂ))+h z • n:=by
    have b:=(dec (Y z)).symm
    rw [(all z hz).1] at b
    change Y z=concentrationPlaneInclusion unit (Complex.exp z*(R:ℂ))+inner ℝ n (Y z) • n
    rwa [←real_inner_comm n (Y z)]
  have smooth(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ (Y:ℂ→E3) z:=by
    have e:(Y:ℂ→E3)=ᶠ[𝓝 z] fun w=>concentrationPlaneInclusion unit (Complex.exp w*(R:ℂ))+h w • n:=by filter_upwards [op.mem_nhds hz] with w hw using graph w hw
    have dp:ContDiffAt ℝ ∞ (fun w:ℂ=>Complex.exp w*(R:ℂ)) z:=by fun_prop
    exact ((((concentrationPlaneInclusion unit).contDiff.contDiffAt.comp z dp).add ((all z hz).2.1.smul contDiffAt_const))).congr_of_eventuallyEq e
  obtain ⟨σ,sg,flux⟩:=connected_realized_log_sheet_flux n unit Y Z F φ R 0 rp emb geo af (fun w hw=>by simpa only [add_zero,show innerSL ℝ n (Z w)=inner ℝ (Z w) n from real_inner_comm (Z w) n] using rep w hw) Y.continuous (fun t=>⟨G t,hG t⟩) h U op conn (fun z hz=>⟨smooth z hz,(all z hz).2.1⟩) graph
  refine ⟨cφ,?_⟩
  intro z hz
  obtain ⟨sv,fx,fy⟩:=flux z hz
  refine ⟨sv.differentiableAt (by simp),?_⟩
  have wp:1≤Real.sqrt (1+((fderiv ℝ h z 1)^2+(fderiv ℝ h z I)^2)/‖Complex.exp z*(R:ℂ)‖^2):=Real.one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  intro d
  exact (the_full_directional_derivative_of_a_physical_conjugate_on_a_log_graph_is_the_rotated_height_differential_divided_by_its_area_factor (fderiv ℝ h z) (fderiv ℝ v z) wp sg fx fy (all z hz).2.2 d).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_logarithmic_graph_in_any_embedded_harmonic_disk_transfers_the_full_relative_height_gradient_bound_to_its_single_physical_conjugate_with_no_additional_continuity_assumption
