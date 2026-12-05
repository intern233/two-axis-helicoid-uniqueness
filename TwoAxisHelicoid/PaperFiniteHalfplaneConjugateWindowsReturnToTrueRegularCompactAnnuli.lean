import TwoAxisHelicoid.PaperEveryFiniteBoundaryConjugateIsReachedOnAProperPhysicalHalfspaceDisk
import TwoAxisHelicoid.PaperTwoExteriorBarriersAreOnlyNeededLocallyAtTheFiniteHalfplaneFace
import TwoAxisHelicoid.PaperTheSameExteriorCKMRPotentialControlsEveryBoundedSubstripOfAnyTrueAxialLeaf
import TwoAxisHelicoid.PaperTranslatedSpatialLogIsRealAnalyticOffItsPole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

/-- A relatively closed one-sided true disk cannot realize a finite
boundary conjugate window solely at the pole or at infinity. This holds
on unbounded height intervals and for either geometric choice of side. -/
theorem TrueAxisDiameterParameter.each_halfplane_face_window_revisits_a_compact_regular_annulus
    {D:Set E3}{m:E3}{t c τ:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)
    (axis:m=e1 ∨ m=e3)(unit:‖m‖=1)(sign:τ=1 ∨ τ= -1){H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (height:∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m)
    (above:∀z∈complexUnitDisk,0<τ*((H z).re-c))
    (closedIn:∀y∈closure D,0<τ*(inner ℝ y m-c)→y∈D) (v:ℝ){d:ℝ}(dp:0<d):
    ∃ρ>0,∃R>ρ,∀η>0,∃z∈complexUnitDisk,|(H z).re-c|<η ∧ |(H z).im-v|<d ∧ dist (h.W (h.forward z)) (c • m)∈Icc ρ R:=by
  let Z:=fun z=>h.W (h.forward z)
  let p:=c • m
  let r:=fun z=>‖Z z-p‖
  let F:=fun z:ℂ=>(τ:ℂ)*(H z-(⟨c,v⟩:ℂ))
  obtain ⟨fa,contact,vals⟩:=h.all_finite_boundary_windows_of_a_signed_halfspace_are_reached axis sign an height above closedIn v
  have rel(z:ℂ)(hz:z∈complexUnitDisk):(F z).re=|(H z).re-c|:=by
    rw [←abs_of_pos (vals z hz).1,(vals z hz).2.1,abs_mul]
    rcases sign with rfl|rfl <;> simp
  have cp:inner ℝ p m=c:=by dsimp [p];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  have away(z:ℂ)(hz:z∈complexUnitDisk):Z z≠p:=by
    intro eq
    have atc:(H z).re=c:=(height z hz).trans ((congrArg (fun y:E3=>inner ℝ y m) eq).trans cp)
    have bad:=above z hz
    rw [atc,sub_self,mul_zero] at bad
    exact lt_irrefl _ bad
  have rc(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt r z:=((h.forward_physical_geometry hz).1.1.continuousAt.sub continuousAt_const).norm
  have rp(z:ℂ)(hz:z∈complexUnitDisk):0<r z:=norm_pos_iff.mpr (sub_ne_zero.mpr (away z hz))
  have lg(z:ℂ)(hz:z∈complexUnitDisk):AnalyticAt ℝ (fun w=>Real.log (r w)) z ∧ 0≤(Δ (fun w=>Real.log (r w))) z:=
    h.translated_log_dist_analytic_subharmonic p hz (away z hz)
  obtain ⟨Q,qc,localQ⟩:=h.exterior_ckmr_potential_on_each_closed_subslab_of_an_arbitrary_axial_leaf axis p
  obtain ⟨⟨R₀,outer⟩,grows⟩:=localQ (c-1) (c+1)
  have window(z:ℂ)(hz:z∈complexUnitDisk)(lo:(F z).re<1):inner ℝ (Z z) m∈Icc (c-1) (c+1):=by
    have both:=abs_lt.mp ((rel z hz) ▸ lo)
    rw [←height z hz]
    constructor <;> linarith [both.1,both.2]
  have esc:=h.signed_halfspace_substrips_escape closedIn
  have prop(a b:ℝ)(ap:0<a)(_bl:b<1)(R:ℝ):∃σ<1,∀z∈complexUnitDisk,σ<‖z‖→(F z).re∈Icc a b→R<r z:=by
    obtain ⟨σ,σ1,far⟩:=esc a b ap (R+‖p‖)
    refine ⟨σ,σ1,?_⟩
    intro z hz rz hgt
    have re:(F z).re=τ*(inner ℝ (Z z) m-c):=(vals z hz).2.1.trans (congrArg (fun y:ℝ=>τ*(y-c)) (height z hz))
    have high:=far z hz rz (re ▸ hgt)
    have tri:‖Z z‖≤r z+‖p‖:=by simpa only [r,sub_add_cancel] using norm_add_le (Z z-p) p
    change R+‖p‖<‖Z z‖ at high
    linarith
  obtain ⟨ρ,ρp,R,Rρ,hit⟩:=local_logarithmic_barriers_force_a_compact_regular_annulus_in_a_halfplane_face_window fa zero_lt_one
    (fun z hz=>(vals z hz).1) contact r Q rc rp lg qc ⟨R₀,fun z hz lo=>outer z hz (window z hz lo)⟩ (fun T=>by
      obtain ⟨R,use⟩:=grows T
      exact ⟨R,fun z hz lo=>use z hz (window z hz lo)⟩) prop dp
  refine ⟨ρ,ρp,R,Rρ,?_⟩
  intro η ep
  obtain ⟨z,hz,low,side,rad⟩:=hit η ep
  exact ⟨z,hz,(rel z hz) ▸ low,(vals z hz).2.2 ▸ side,by simpa only [dist_eq_norm] using rad⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.each_halfplane_face_window_revisits_a_compact_regular_annulus
