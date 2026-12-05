import TwoAxisHelicoid.PaperActualTranslatedPolePropernessInEveryFiniteConjugateWindow
import TwoAxisHelicoid.PaperInwardAndOutwardBarriersForceACompactRegularPhysicalRing
import TwoAxisHelicoid.PaperTranslatedSpatialLogIsRealAnalyticOffItsPole
import TwoAxisHelicoid.PaperExteriorCKMRPotentialOnTheEntireActualFiniteAxialSlab
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Bornology Laplacian
open scoped Topology RealInnerProductSpace ContDiff

/-- The material that realizes a finite conjugate-height window near
either boundary plane of the true reflected disk must revisit some fixed
compact physical annulus, excluding both the axial pole and all infinity. -/
theorem TrueAxisDiameterParameter.each_finite_conjugate_window_revisits_a_compact_physical_annulus
    {D:Set E3}{m:E3}{t lo hi:ℝ}(h:TrueAxisDiameterParameter D m t (Ioo lo hi))(axis:m=e1 ∨ m=e3)(unit:‖m‖=1)
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (height:∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)(cl:closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi)
    (esc:∀b c:ℝ,lo<b→c<hi→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→(H z).re∈Icc b c→R<‖h.W (h.forward z)‖)
    (c v:ℝ)(face:c=lo ∨ c=hi){d:ℝ}(dp:0<d):
    ∃ρ>0,∃R>ρ,∀η>0,∃z∈complexUnitDisk,|(H z).re-c|<η ∧ |(H z).im-v|<d ∧ dist (h.W (h.forward z)) (c • m)∈Icc ρ R:=by
  let p:=c • m
  let Z:=fun z=>h.W (h.forward z)
  let r:=fun z=>‖Z z-p‖
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have lp:=sub_pos.mpr ((range 0 zero).1.trans (range 0 zero).2)
  obtain ⟨away,J,ja,contact,values,prop⟩:=h.inward_finite_face_chart_has_proper_spatial_radius unit an height range cl esc c v face
  obtain ⟨Q,qc,outer,grows⟩:=h.exterior_ckmr_potential_on_the_whole_finite_slab axis p (fun z hz=>height z hz ▸ range z hz)
  have rc(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt r z:=((h.forward_physical_geometry hz).1.1.continuousAt.sub continuousAt_const).norm
  have rp(z:ℂ)(hz:z∈complexUnitDisk):0<r z:=norm_pos_iff.mpr (sub_ne_zero.mpr (away z hz))
  have lg(z:ℂ)(hz:z∈complexUnitDisk):AnalyticAt ℝ (fun w=>Real.log (r w)) z ∧ 0≤(Δ (fun w=>Real.log (r w))) z:=
    h.translated_log_dist_analytic_subharmonic p hz (away z hz)
  obtain ⟨ρ,ρp,R,Rρ,each⟩:=two_logarithmic_barriers_force_a_compact_physical_annulus_in_each_face_window ja lp
    (fun z hz=>(values z hz).1) contact r Q rc rp lg qc outer grows prop dp
  refine ⟨ρ,ρp,R,Rρ,?_⟩
  intro η ep
  obtain ⟨z,hz,low,side,rad⟩:=each η ep
  exact ⟨z,hz,(values z hz).2.1 ▸ low,(values z hz).2.2 ▸ side,by simpa only [dist_eq_norm] using rad⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.each_finite_conjugate_window_revisits_a_compact_physical_annulus
