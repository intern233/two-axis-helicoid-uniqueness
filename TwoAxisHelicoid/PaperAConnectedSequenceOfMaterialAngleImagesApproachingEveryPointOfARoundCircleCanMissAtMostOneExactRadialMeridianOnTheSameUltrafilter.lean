import TwoAxisHelicoid.PaperRealCoordinateOffTwoIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
/-- If one fixed circle point is absent, the stereographic coordinate about it puts every other specified point strictly between two actual observations. The conclusion is exact membership on the original filter. -/
theorem every_exact_point_except_a_missing_one_is_eventually_in_each_connected_asymptotically_full_circle_image
    {ι:Type*}{l:Filter ι}{A:ι→Set ℂ}{r:ℝ}(rp:0<r)
    (pre:∀ᶠ i in l,IsPreconnected (A i))(radius:∀ᶠ i in l,∀y∈A i,‖y‖=r)
    (full:∀z:ℂ,‖z‖=r→∀U∈𝓝 z,∀ᶠ i in l,((A i)∩U).Nonempty)
    {p q:ℂ}(pn:‖p‖=r)(qn:‖q‖=r)(diff:p≠q)(miss:∀ᶠ i in l,q∉A i):
    ∀ᶠ i in l,p∈A i:=by
  let f:=roundBoundaryReal p q
  let g:=roundBoundaryRealInverse p q
  obtain ⟨_,fg,gf⟩:=round_boundary_real_coordinate_inverse (norm_ne_zero_iff.mp (qn ▸ rp.ne')) diff (pn.trans qn.symm)
  let lo:=g (f p-1)
  let hi:=g (f p+1)
  have ls:=fg (f p-1)
  have hs:=fg (f p+1)
  have cl:ContinuousAt f lo:=(gf _ ls.1 ls.2.1).2
  have ch:ContinuousAt f hi:=(gf _ hs.1 hs.2.1).2
  have less:f lo<f p:=by rw [show f lo=f p-1 from ls.2.2];linarith
  have more:f p<f hi:=by rw [show f hi=f p+1 from hs.2.2];linarith
  have lower:f ⁻¹' Iio (f p)∈𝓝 lo:=cl.preimage_mem_nhds (Iio_mem_nhds less)
  have upper:f ⁻¹' Ioi (f p)∈𝓝 hi:=ch.preimage_mem_nhds (Ioi_mem_nhds more)
  filter_upwards [pre,radius,miss,full lo (ls.1.trans qn) _ lower,full hi (hs.1.trans qn) _ upper] with i pc cir absent left right
  obtain ⟨y,ya,yl⟩:=left
  obtain ⟨z,za,zr⟩:=right
  have c:ContinuousOn f (A i):=fun u hu=>(gf u ((cir u hu).trans qn.symm) (fun e=>absent (e ▸ hu))).2.continuousWithinAt
  have mid:f p∈uIcc (f y) (f z):=by rw [uIcc_of_le ((show f y<f p from yl).trans (show f p<f z from zr)).le];exact ⟨yl.le,zr.le⟩
  obtain ⟨u,ua,hit⟩:=(pc.image f c).ordConnected.uIcc_subset (mem_image_of_mem f ya) (mem_image_of_mem f za) mid
  have ueq:u=p:=(gf u ((cir u ua).trans qn.symm) (fun e=>absent (e ▸ ua))).1.symm.trans
    ((congrArg g hit).trans (gf p (pn.trans qn.symm) diff).1)
  exact ueq ▸ ua
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exact_point_except_a_missing_one_is_eventually_in_each_connected_asymptotically_full_circle_image
