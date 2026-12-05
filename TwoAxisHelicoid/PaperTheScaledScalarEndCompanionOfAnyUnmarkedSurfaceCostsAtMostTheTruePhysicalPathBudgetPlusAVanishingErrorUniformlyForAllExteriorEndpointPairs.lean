import TwoAxisHelicoid.PaperTheTrueOriginalEndCompanionControlsAllPhysicalPathDetoursBetweenExteriorPointsEvenWhenThePathsCrossTheTopologyCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The additive core error in the unrestricted end-companion estimate
vanishes on every shrinking physical scale, uniformly in the direction and
in both exterior endpoints. -/
theorem eventually_all_scaled_original_companion_height_chords_between_points_outside_a_fixed_scaled_ball_are_bounded_by_their_unrestricted_physical_path_cost_plus_any_positive_error
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {K:Set s.carrier}{Y R:s.carrier→Fin 3→ℝ}(kc:IsCompact K)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {e δ:ℝ}(ep:0<e)(dp:0<δ):
    let Z:=coordinateToEuclidean ∘ s.position
    let X:=fun i (p:s.carrier)=>a i • Z p
    let W:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    ∀ᶠ i in atTop,∀n:E3,‖n‖=1→∀p q:s.carrier,e≤‖X i p‖→e≤‖X i q‖→
      ∀B:ℝ,HasShortPhysicalPath (X i) p q B→|inner ℝ (W i q-W i p) n|≤B+δ := by
  intro Z X W
  obtain ⟨D,C,_,_,bounds⟩:=every_true_original_end_companion_has_a_uniform_additive_bound_for_all_unrestricted_original_paths_including_those_crossing_the_topology_core s K Y R law kc
  have van(b:ℝ):Tendsto (fun i=>a i*b) atTop (𝓝 0):=by simpa only [zero_mul] using sh.mul_const b
  filter_upwards [(van D).eventually_lt_const ep,(van C).eventually_lt_const dp] with i small err n unit p q pp qq B path
  have normZ(u:s.carrier):‖X i u‖=a i*‖Z u‖:=by rw [show X i u=a i • Z u from rfl,norm_smul,Real.norm_of_nonneg (ap i).le]
  have far(u:s.carrier)(h:e≤‖X i u‖):D≤‖Z u‖:=by
    rw [normZ] at h
    by_contra! low
    linarith only [mul_le_mul_of_nonneg_left low.le (ap i).le,small,h]
  have scale(u v:s.carrier):dist (Z u) (Z v)=(a i)⁻¹*dist (X i u) (X i v):=by
    change dist (Z u) (Z v)=(a i)⁻¹*dist (a i • Z u) (a i • Z v)
    rw [dist_smul₀,Real.norm_of_nonneg (ap i).le,←mul_assoc,inv_mul_cancel₀ (ap i).ne',one_mul]
  have raw:=bounds n unit p q (far _ pp) (far _ qq) _ (path.of_dist_scale (inv_pos.mpr (ap i)) scale)
  change |inner ℝ (a i • coordinateToEuclidean (Y q)-a i • coordinateToEuclidean (Y p)) n|≤B+δ
  rw [←smul_sub,real_inner_smul_left,abs_mul,abs_of_pos (ap i)]
  apply (mul_le_mul_of_nonneg_left raw (ap i).le).trans
  change a i*((a i)⁻¹*B+C)≤B+δ
  rw [mul_add,←mul_assoc,mul_inv_cancel₀ (ap i).ne',one_mul]
  linarith only [err]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventually_all_scaled_original_companion_height_chords_between_points_outside_a_fixed_scaled_ball_are_bounded_by_their_unrestricted_physical_path_cost_plus_any_positive_error
