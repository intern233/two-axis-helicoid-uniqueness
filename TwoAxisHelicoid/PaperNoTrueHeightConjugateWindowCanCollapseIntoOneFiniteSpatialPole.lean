import TwoAxisHelicoid.PaperFiniteHeightConjugateWindowCannotCollapseToMinusInfinity
import TwoAxisHelicoid.PaperTranslatedSpatialLogIsRealAnalyticOffItsPole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Bornology Laplacian
open scoped Topology RealInnerProductSpace ContDiff

/-- A face window on the true reflected disk has material samples a
uniform positive spatial distance from every one specified point outside
the leaf, even as their distance in height to that face tends to zero. -/
theorem TrueAxisDiameterParameter.every_finite_conjugate_window_misses_the_spatial_pole
    {D:Set E3}{m:E3}{t:ℝ}{I:Set ℝ}(h:TrueAxisDiameterParameter D m t I)
    (p:E3)(off:∀z∈complexUnitDisk,h.W (h.forward z)≠p)
    {J:ℂ→ℂ}(ja:AnalyticOnNhd ℂ J complexUnitDisk){L:ℝ}(lp:0<L)
    (above:∀z∈complexUnitDisk,0<(J z).re)(contact:(0:ℂ)∈closure (J '' complexUnitDisk))
    (proper:∀a b:ℝ,0<a→b<L→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→(J z).re∈Icc a b→R<‖h.W (h.forward z)‖)
    {d:ℝ}(dp:0<d):
    ∃ρ>0,∀η>0,∃z∈complexUnitDisk,(J z).re<η ∧ |(J z).im|<d ∧ ρ≤dist (h.W (h.forward z)) p:=by
  let Z:=h.W ∘ h.forward
  let G:=fun z=>Real.log ‖Z z-p‖
  have sub(z:ℂ)(hz:z∈complexUnitDisk):AnalyticAt ℝ G z ∧ 0≤(Δ G) z:=
    h.translated_log_dist_analytic_subharmonic p hz (off z hz)
  have ev(a b K:ℝ)(pa:0<a)(bL:b<L):∃r<1,∀z∈complexUnitDisk,r<‖z‖→(J z).re∈Icc a b→G z<K ∨ 0<G z:=by
    obtain ⟨r,r1,far⟩:=proper a b pa bL (‖p‖+1)
    refine ⟨r,r1,fun z hz rz mid=>Or.inr (Real.log_pos ?_)⟩
    have tri:‖Z z‖≤‖Z z-p‖+‖p‖:=by simpa only [sub_add_cancel] using norm_add_le (Z z-p) p
    have large:‖p‖+1<‖Z z‖:=far z hz rz mid
    linarith
  obtain ⟨B,each⟩:=proper_substrip_subharmonic_potential_cannot_collapse_on_a_whole_face_window ja lp above contact
    (fun z hz=>(sub z hz).1.continuousAt) dp ⟨1,zero_lt_one,fun z hz _ _=>sub z hz⟩ ev
  refine ⟨Real.exp B,Real.exp_pos _,?_⟩
  intro η ep
  obtain ⟨z,hz,small,angle,bound⟩:=each η ep
  refine ⟨z,hz,small,angle,?_⟩
  rw [dist_eq_norm]
  exact (Real.exp_le_exp.mpr bound).trans_eq (Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (off z hz))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.every_finite_conjugate_window_misses_the_spatial_pole
