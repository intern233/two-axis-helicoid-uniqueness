import TwoAxisHelicoid.PaperAUnifiedInteriorHolomorphicCoordinateAtEverySlabFaceWindow
import TwoAxisHelicoid.PaperOneReflectedPhysicalDiskRealizesFullStripAndAllProperSubstrips
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Either face has a genuine complex inward coordinate vanishing at the
prescribed height-conjugate value. The translated distance is positive,
and its properness on closed substrips holds in that same coordinate. -/
theorem TrueAxisDiameterParameter.inward_finite_face_chart_has_proper_spatial_radius
    {D:Set E3}{m:E3}{t lo hi:ℝ}(h:TrueAxisDiameterParameter D m t (Ioo lo hi))(unit:‖m‖=1)
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (height:∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)(cl:closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi)
    (esc:∀b c:ℝ,lo<b→c<hi→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→(H z).re∈Icc b c→R<‖h.W (h.forward z)‖)
    (c v:ℝ)(face:c=lo ∨ c=hi):
    let p:=c • m
    let Z:=fun z=>h.W (h.forward z)
    let r:=fun z=>‖Z z-p‖
    (∀z∈complexUnitDisk,Z z≠p) ∧
    ∃J:ℂ→ℂ,AnalyticOnNhd ℂ J complexUnitDisk ∧ (0:ℂ)∈closure (J '' complexUnitDisk) ∧
      (∀z∈complexUnitDisk,0<(J z).re ∧ (J z).re=|(H z).re-c| ∧ |(J z).im|=|(H z).im-v|) ∧
      ∀a b:ℝ,0<a→b<hi-lo→∀R:ℝ,∃σ<1,∀z∈complexUnitDisk,σ<‖z‖→(J z).re∈Icc a b→R<r z:=by
  intro p Z r
  have cp:inner ℝ p m=c:=by dsimp [p];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  refine ⟨?_,?_⟩
  · intro z hz eq
    have atc:(H z).re=c:=by rw [height z hz];exact (congrArg (fun y=>inner ℝ y m) eq).trans cp
    rcases face with low|high
    · exact (range z hz).1.ne' (atc.trans low)
    · exact (range z hz).2.ne (atc.trans high)
  · obtain ⟨J,ja,contact,values,closed⟩:=centered_inward_complex_height_at_any_finite_face_value an range cl c v face
    refine ⟨J,ja,contact,values,?_⟩
    intro a b ap bl R
    obtain ⟨u,k,lu,kh,inc⟩:=closed a b ap bl
    obtain ⟨σ,σ1,out⟩:=esc u k lu kh (R+‖p‖)
    refine ⟨σ,σ1,?_⟩
    intro z hz away lev
    have far:R+‖p‖<‖Z z‖:=out z hz away (inc z hz lev)
    have tri:‖Z z‖≤r z+‖p‖:=by simpa only [r,sub_add_cancel] using norm_add_le (Z z-p) p
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.inward_finite_face_chart_has_proper_spatial_radius
