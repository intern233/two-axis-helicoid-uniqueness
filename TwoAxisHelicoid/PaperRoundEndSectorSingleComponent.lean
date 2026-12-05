import TwoAxisHelicoid.PaperIdealOpenSectorMissesMaterialLine
import Mathlib.Analysis.Complex.Convex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology
/-- A material condition valid throughout an angular neighborhood
holds there within a single connected component of the allowed set. -/
theorem round_end_sector_has_one_material_component
    {M:Type*}[TopologicalSpace M](d:OpenPartialHomeomorph M ℂ){r R:ℝ}
    (rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (u:RoundEndIdealCircle r)(V:Set M)
    (near:∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (u:ℂ),d.symm z∈V):
    ∃q∈V,∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (u:ℂ), d.symm z∈connectedComponentIn V q:=by
  let p:ℂ:=u
  have ep:‖p‖=r:=u.property
  have pn:p≠0:=norm_pos_iff.mp (ep ▸ rp)
  have inner:∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] p,‖z‖<R:=
    mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (ep.trans_lt rr)))
  obtain ⟨δ,dp,hit⟩:=Metric.mem_nhdsWithin_iff.mp (near.and inner)
  let P(w:ℂ):=p*Complex.exp w
  have cP:Continuous P:=continuous_const.mul Complex.continuous_exp
  obtain ⟨a,ap,close⟩:=Metric.continuousAt_iff.mp (cP.continuousAt (x:=0)) δ dp
  let D:Set ℂ:=ball 0 a ∩ {w:ℂ|0<w.re}
  have good(w:ℂ)(hw:w∈D):d.symm (P w)∈V ∧ P w∈d.target:=by
    have small:dist (P w) p<δ:=by simpa [P] using close (show dist w 0<a from hw.1)
    have lo:r<‖P w‖:=by
      change r<‖p*Complex.exp w‖
      rw [norm_mul,ep,norm_exp]
      exact lt_mul_of_one_lt_right rp (Real.one_lt_exp_iff.mpr hw.2)
    have pair:=hit ⟨small,lo⟩
    refine ⟨pair.1,?_⟩
    rw [target];exact ⟨lo,pair.2⟩
  have pr:IsPreconnected D:=((convex_ball (0:ℂ) a).inter (convex_halfSpace_re_gt 0)).isPreconnected
  let f(w:ℂ):=d.symm (P w)
  have cf:ContinuousOn f D:=d.continuousOn_symm.comp cP.continuousOn (fun w hw=>(good w hw).2)
  let b:ℂ:=(a/2:ℝ)
  have hb:b∈D:=by
    refine ⟨?_,?_⟩
    · change dist ((a/2:ℝ):ℂ) 0<a
      rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos ap)]
      exact half_lt_self ap
    · exact half_pos ap
  have maps:f '' D⊆V:=by rintro _ ⟨w,hw,rfl⟩;exact (good w hw).1
  have cover: f '' D⊆connectedComponentIn V (f b):=
    (pr.image f cf).subset_connectedComponentIn ⟨b,hb,rfl⟩ maps
  refine ⟨f b,(good b hb).1,?_⟩
  let ℓ(z:ℂ):=Complex.log (z/p)
  have shift:ContinuousAt ℓ p:=(continuousAt_clog (by rw [div_self pn];exact one_mem_slitPlane)).comp (continuousAt_id.div_const p)
  have at0:ℓ p=0:=by simp [ℓ]
  have lim:Tendsto ℓ (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝 0):=at0 ▸ shift.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin,lim.eventually (ball_mem_nhds 0 ap)] with z lo h
  have rz:r<‖z‖:=lo
  have zn:z≠0:=norm_pos_iff.mp (rp.trans rz)
  have hℓ:0<(ℓ z).re:=by
    change 0<(Complex.log (z/p)).re
    rw [log_re,norm_div,ep]
    exact Real.log_pos ((one_lt_div rp).mpr rz)
  apply cover
  refine ⟨ℓ z,⟨h,hℓ⟩,?_⟩
  change d.symm (p*Complex.exp (Complex.log (z/p)))=d.symm z
  rw [Complex.exp_log (div_ne_zero zn pn)]
  congr 1
  field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_end_sector_has_one_material_component
