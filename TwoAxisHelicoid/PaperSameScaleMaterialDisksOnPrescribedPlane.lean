import TwoAxisHelicoid.PaperLargePlanarDisksAtEquatorialRows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- On a single prescribed secondary scale, each fixed nonzero point in
the concentration plane carries genuine material disks with radius one
quarter of its distance from the origin. -/
theorem secondary_disk_rows_rescale_to_fixed_centers
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {n:E3} (unit:‖n‖=1)
    (rows:∀k:ℕ,∀z:E3,∀ᶠ j in (l:Filter ℕ), ‖z‖/2<‖centralHeightPlaneBase n z‖ → 0<‖z‖ →
      Nonempty (PhysicalPlanarDiskFamily (fun q=> (a j/‖z‖) • coordinateToEuclidean (s.position q))
        (‖z‖⁻¹ • centralHeightPlaneBase n z) unit (1/4) ‖z‖⁻¹ (k+2)))
    (k:ℕ) {v:E3} (zero:inner ℝ v n=0) (vn:v≠0) {R:ℝ} (rp:0<R):
    ∀ᶠ j in (l:Filter ℕ),Nonempty (PhysicalPlanarDiskFamily
      (fun q=>(a j/R) • coordinateToEuclidean (s.position q)) v unit (‖v‖/4) R⁻¹ (k+2)):=by
  have vp:0<‖v‖:=norm_pos_iff.mpr vn
  have norm:‖R • v‖=R*‖v‖:=by rw [norm_smul,Real.norm_of_nonneg rp.le]
  have high:0<‖R • v‖:=norm ▸ mul_pos rp vp
  have base:centralHeightPlaneBase n (R • v)=R • v:=by simp only [centralHeightPlaneBase,real_inner_smul_left,zero,mul_zero,zero_smul,sub_zero]
  filter_upwards [rows k (R • v)] with j ev
  obtain ⟨F⟩:=ev (by rw [base];linarith only [high]) high
  let D:=F.dilate vp
  have eq1:‖v‖*(a j/‖R • v‖)=a j/R:=by rw [norm];field_simp
  have eq2:‖v‖*‖R • v‖⁻¹=R⁻¹:=by rw [norm];field_simp
  have eq4:‖v‖*(1/4)=‖v‖/4:=by ring
  have back:‖v‖*(‖R • v‖⁻¹*R)=1:=by rw [←mul_assoc,eq2,inv_mul_cancel₀ rp.ne']
  exact ⟨by simpa only [smul_smul,eq1,eq2,base,back,one_smul,eq4] using D⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.secondary_disk_rows_rescale_to_fixed_centers
