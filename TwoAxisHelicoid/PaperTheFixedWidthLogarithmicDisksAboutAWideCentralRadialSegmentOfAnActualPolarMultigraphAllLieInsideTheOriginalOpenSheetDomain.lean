import TwoAxisHelicoid.AlmostFlatSubsectorStrip
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology
theorem the_closed_logarithmic_disks_about_an_entire_radial_segment_in_a_wide_central_sector_are_all_contained_in_the_actual_open_multigraph_domain
    {a L α θ r R W:ℝ}{N:ℕ}(rp:0<r)(le:r≤R)(low:Real.log a+W<Real.log r)(high:Real.log R+W<Real.log L)
    (left:α+W<θ)(right:θ+W<α+2*Real.pi*(N:ℝ)):
    let x:ℂ:=⟨Real.log r,θ⟩
    let z:ℂ:=⟨Real.log R,θ⟩
    ∀v∈segment ℝ x z,closedBall v W⊆almostFlatLogRegion a L α N:=by
  intro x z v vin p member
  obtain ⟨s,t,sn,tn,sum,eq⟩:=vin
  have per: v.im=θ:=by rw [←eq];simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,x,z];linear_combination θ*sum
  have radial:=Real.log_le_log rp le
  have vL:Real.log r≤v.re:=by rw [←eq];simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,x,z];nlinarith only [mul_le_mul_of_nonneg_left radial tn,show (s+t)*Real.log r=Real.log r by rw [sum,one_mul]]
  have vH:v.re≤Real.log R:=by rw [←eq];simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,x,z];nlinarith only [mul_le_mul_of_nonneg_left radial sn,show (s+t)*Real.log R=Real.log R by rw [sum,one_mul]]
  have diff:‖p-v‖≤W:=by simpa only [mem_closedBall,dist_eq_norm] using member
  have re:=abs_le.mp ((Complex.abs_re_le_norm (p-v)).trans diff)
  have im:=abs_le.mp ((Complex.abs_im_le_norm (p-v)).trans diff)
  rw [Complex.sub_re] at re;rw [Complex.sub_im,per] at im
  exact ⟨by linarith only [low,vL,re.1],by linarith only [high,vH,re.2],by linarith only [left,im.1],by linarith only [right,im.2]⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_closed_logarithmic_disks_about_an_entire_radial_segment_in_a_wide_central_sector_are_all_contained_in_the_actual_open_multigraph_domain
