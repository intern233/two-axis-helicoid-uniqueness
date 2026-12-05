import TwoAxisHelicoid.PaperTwoNearbyRemoteOriginalCurvatureMarksBelongToOneExpandingTrueEmbeddedDiskInTheirSeparationUnitsAndAreJoinedInOneFixedNormalizedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The bounded material connection to the unit contact sweeps the
entire fixed height interval in the same component of one genuine
expanding disk at each sufficiently late original index. -/
theorem every_positive_unit_first_crossing_in_a_shrinking_zoom_of_a_remote_core_of_diverging_normalized_curvature_has_a_single_bounded_path_in_one_expanding_true_disk_sweeping_all_intermediate_heights:
    ∃P>0,∀s:PaperSurface,{l:Filter ℕ}→∀{a:ℕ→ℝ}(p z:ℕ→s.carrier)(n:E3){γ:ℝ},
    (∀i,0<a i)→Tendsto a l (𝓝 0)→
    let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let t:=fun i=>dist (X i (z i)) (X i (p i))
    let Y:=fun i (v:s.carrier)=>(t i)⁻¹ • (a i • s.position v-a i • s.position (p i))
    let Z:=fun i (v:s.carrier)=>coordinateToEuclidean (Y i v)
    Tendsto (fun i=>‖X i (p i)‖) l (𝓝 1)→Tendsto t l (𝓝 0)→Tendsto (fun i=>t i*κ i (p i)) l atTop→
    (∀ᶠ i in l,0<t i ∧ γ*t i< inner ℝ (X i (z i)-X i (p i)) n)→
    ∀ᶠ i in l,∃R>1/(10*t i),∃V:Set s.carrier,p i∈V ∧ z i∈V ∧ ThinSlabVerticalDisk s.carrier (Y i) V R 2 ∧
      ∃β:Path (p i) (z i),(∀u:unitInterval,β u∈V ∧ ‖Z i (β u)‖<P) ∧
        ∀h∈Icc (0:ℝ) γ,∃u:unitInterval,inner ℝ (Z i (β u)) n=h := by
  obtain ⟨P,pp,build⟩:=two_nearby_remote_material_marks_of_large_separation_times_curvature_share_one_expanding_disk_and_admit_a_path_in_a_fixed_ball_in_their_separation_units
  refine ⟨P,pp,?_⟩
  intro s l a p z n γ ap az X κ t Y Z norm tiny large event
  obtain ⟨B,_,disks⟩:=build s
  have bz:Tendsto (fun i=>a i*B) l (𝓝 0):=by simpa only [zero_mul] using az.mul_const B
  have pz:Tendsto (fun i=>P*t i) l (𝓝 0):=by simpa only [mul_zero] using tiny.const_mul P
  filter_upwards [event,bz.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),pz.eventually_lt_const (show (0:ℝ)<1/5 by norm_num),norm.eventually_const_lt (show (1:ℝ)/2<1 by norm_num),large.eventually_ge_atTop 1] with i ⟨tp,sg⟩ cost small near big
  have far:a i*B+1/4≤‖X i (p i)‖:=by linarith only [cost,near]
  obtain ⟨R,size,V,pin,qin,disk,β,arc⟩:=disks (ap i) (p i) (z i) tp far small big
  have rb:1/(10*t i)<R/(2*t i):=by
    apply (div_lt_div_iff₀ (by positivity : 0<10*t i) (by positivity : 0<2*t i)).mpr
    nlinarith only [mul_lt_mul_of_pos_right size.1 tp]
  refine ⟨_,rb,V,pin,qin,disk,β,arc,?_⟩
  intro h side
  let f:=fun v:s.carrier=>inner ℝ (Z i v) n
  have cf:Continuous f:=by
    have xc:Continuous (X i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    have zc:Continuous (Z i):=by
      simp only [Z,Y,map_smul,map_sub]
      exact (continuous_const (y:=(t i)⁻¹)).smul (xc.sub (continuous_const (y:=X i (p i))))
    exact zc.inner continuous_const
  have lo:f (p i)=0:=by simp only [f,Z,Y,sub_self,smul_zero,map_zero,inner_zero_left]
  have hi:γ<f (z i):=by
    change γ< inner ℝ (coordinateToEuclidean ((t i)⁻¹ • (a i • s.position (z i)-a i • s.position (p i)))) n
    rw [map_smul,map_sub,real_inner_smul_left,←div_eq_inv_mul,lt_div_iff₀ tp]
    simpa only [map_smul] using sg
  obtain ⟨_,⟨u,rfl⟩,hit⟩:=(isPreconnected_range β.continuous).intermediate_value β.source_mem_range β.target_mem_range cf.continuousOn (show h∈Icc (f (p i)) (f (z i)) from ⟨lo ▸ side.1,side.2.trans hi.le⟩)
  exact ⟨u,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_unit_first_crossing_in_a_shrinking_zoom_of_a_remote_core_of_diverging_normalized_curvature_has_a_single_bounded_path_in_one_expanding_true_disk_sweeping_all_intermediate_heights
