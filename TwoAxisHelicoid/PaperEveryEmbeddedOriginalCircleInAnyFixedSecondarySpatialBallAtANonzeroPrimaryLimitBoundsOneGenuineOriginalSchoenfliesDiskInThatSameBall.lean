import TwoAxisHelicoid.PaperEveryClosedOriginalTrackInAnOffOriginScaledBallHasAGenuineMaterialDiskWithTheExactSameBoundary
import TwoAxisHelicoid.PaperEachFixedSecondarySpatialWindowAtANonzeroPrimaryLimitEventuallyClearsEveryFixedOriginalCoreWithExactDistanceScaling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem every_simple_closed_original_material_circle_in_any_fixed_ball_at_a_remote_secondary_scale_has_an_exact_schoenflies_filling_inside_that_ball
    {ι:Type*}(s:PaperSurface){l:Filter ι}{a t:ι→ℝ}{o:ι→E3}{w:E3}
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (nz:w≠0)(ow:Tendsto o l (𝓝 w))(c:E3)(R:ℝ):
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i)
    ∀ᶠ i in l,∀γ:sphere (0:ℂ) 1→s.carrier,IsEmbedding γ → (∀z,Z i (γ z)∈ball c R) →
      ∃F:ℂ→s.carrier,IsOpenEmbedding F ∧ (∀z,Z i (F z)∈ball c R) ∧ ∀z:sphere (0:ℂ) 1,F (z:ℂ)=γ z := by
  intro Z
  have disks:=all_ball_components_on_any_shrinking_secondary_zoom_at_a_nonzero_primary_position_are_actual_open_disks s ap tp az tz nz ow c R
  let :LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  filter_upwards [disks] with i disks γ emb fit
  let X:=Z i
  let u₀:sphere (0:ℂ) 1:=⟨1,by simp⟩
  let V:=connectedComponentIn (X ⁻¹' ball c R) (γ u₀)
  have cx:Continuous X:=by
    change Continuous (fun q=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i))
    exact (((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)).sub (continuous_const (y:=o i))).const_smul (t i)⁻¹
  have op:IsOpen V:=(isOpen_ball.preimage cx).connectedComponentIn
  have rangeIn:range γ⊆V:=by
    have rank:1<Module.rank ℝ ℂ:=by rw [Complex.rank_real_complex];norm_num
    let :PreconnectedSpace (sphere (0:ℂ) 1):=isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank (0:ℂ) 1)
    exact (isPreconnected_range emb.continuous).subset_connectedComponentIn (mem_range_self u₀) (by rintro _ ⟨t,rfl⟩;exact fit t)
  obtain ⟨d⟩:=disks (γ u₀) (fit u₀)
  obtain ⟨F,fe,inside,eq⟩:=a_closed_material_circle_in_a_true_open_disk_has_an_exact_schoenflies_filling op d γ emb rangeIn
  exact ⟨F,fe,fun z=>connectedComponentIn_subset (X ⁻¹' ball c R) (γ u₀) (inside (mem_range_self z)),eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_simple_closed_original_material_circle_in_any_fixed_ball_at_a_remote_secondary_scale_has_an_exact_schoenflies_filling_inside_that_ball
