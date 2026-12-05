import TwoAxisHelicoid.PaperEveryClusterDirectionOfAccuratelySampledMovingOriginalCentralPlanesAtAnyTrueBlowdownIsTheGenuinePlaneNormalOfThatAtlas
import TwoAxisHelicoid.PaperOnACommonFilterConvergingRatiosOfGenuineOriginalDilationsTransportEveryPhysicalMaterialWitnessAndEveryTrueCurvatureConcentrationWithTheExactChangeOfSpatialScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Even without constructing a second atlas, every accurate material
normal cluster at a comparable scale is the genuine central plane of the
first atlas. The ratio only has to converge on its actual ultrafilter. -/
theorem RawEndLimit.the_cluster_plane_direction_detected_by_real_material_at_any_comparable_scale_is_an_actual_central_plane_of_this_same_blowdown
    {s:PaperSurface} {a b:ℕ→ℝ} (D:RawEndLimit s a) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (bp:∀i,0<b i) {k:ℝ} (kp:0<k) (ratio:Tendsto (fun i=>b i/a i) (D.l:Filter ℕ) (𝓝 k))
    {m:E3} (conv:Tendsto (fun i=>u (b i)) (D.l:Filter ℕ) (𝓝 m)):
    IsFlatBlowdownPlane D.atlas m 0 := by
  let X:=coordinateToEuclidean ∘ s.position
  have bz:Tendsto b (D.l:Filter ℕ) (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (D.atlas.positive _).ne',mul_zero] using ratio.mul (D.shrinks.mono_left D.finer)
  have pos:Tendsto b (D.l:Filter ℕ) (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨bz,.of_forall bp⟩
  have mu : ‖m‖=1 := tendsto_nhds_unique conv.norm (by simpa only [choice.1] using (tendsto_const_nhds (f:=(D.l:Filter ℕ)) (x:=(1:ℝ))))
  have ir : Tendsto (fun i=>a i/b i) (D.l:Filter ℕ) (𝓝 k⁻¹) := by simpa only [inv_div] using ratio.inv₀ kp.ne'
  obtain ⟨x,hx,free⟩ := physical_affine_plane_has_point_off_one_dimensional_set D.dimension mu 0
  obtain ⟨_,un,orth⟩ := original_geometric_normal_in_physical_chart s rfl normal
  apply D.atlas.flat_plane_of_original_normal_approximations D.finer D.regular D.hits D.outside (N ∘ X) un orth mu ⟨x,free,(real_inner_comm _ _).trans hx⟩
  intro y plane ρ ε rp ep
  have pl : inner ℝ (k • y) m=0 := by rw [real_inner_smul_left,plane,mul_zero]
  let test := fun (_:ℕ) (p:s.carrier) => ‖(N ∘ X) p-m‖<ε ∨ ‖(N ∘ X) p+m‖<ε
  have witness (V:Set E3) (nv:V∈𝓝 (k • y)) : ∀ᶠ i in (D.l:Filter ℕ),∃p:s.carrier,b i • X p∈V ∧ test i p := by
    obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp nv
    have h:=a_limit_of_increasingly_accurately_sampled_moving_spatial_planes_is_witnessed_in_every_position_and_normal_window_of_the_fixed_limiting_plane X (N ∘ X) (fun i=>choice.1 (b i)) conv (fun R e he=>pos.eventually (choice.2 R e he)) (k • y) pl pr ep
    exact h.mono (fun i ⟨p,near,ok⟩=>⟨p,sub (mem_ball.mpr near),ok⟩)
  have ny:ball y ρ ∈ 𝓝 (k⁻¹ • (k • y)) := by rw [smul_smul,inv_mul_cancel₀ kp.ne',one_smul]; exact ball_mem_nhds y rp
  exact converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter bp ir X test witness (ball y ρ) ny

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.the_cluster_plane_direction_detected_by_real_material_at_any_comparable_scale_is_an_actual_central_plane_of_this_same_blowdown
