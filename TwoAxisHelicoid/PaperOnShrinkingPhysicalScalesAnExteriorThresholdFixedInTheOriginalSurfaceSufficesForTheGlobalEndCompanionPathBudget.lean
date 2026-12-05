import TwoAxisHelicoid.PaperTheTrueOriginalEndCompanionControlsAllPhysicalPathDetoursBetweenExteriorPointsEvenWhenThePathsCrossTheTopologyCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The additive core error in the unrestricted end-companion estimate
vanishes on every shrinking physical scale, uniformly in the direction and
in both exterior endpoints. -/
theorem a_fixed_unscaled_exterior_threshold_is_enough_for_the_uniform_scaled_end_companion_path_bound_with_vanishing_error
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {K:Set s.carrier}{Y R:s.carrier→Fin 3→ℝ}(kc:IsCompact K)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
:
    let Z:=coordinateToEuclidean ∘ s.position
    let X:=fun i (p:s.carrier)=>a i • Z p
    let W:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    ∃D>0,∀δ>0,∀ᶠ i in atTop,∀n:E3,‖n‖=1→∀p q:s.carrier,D≤‖Z p‖→D≤‖Z q‖→
      ∀B:ℝ,HasShortPhysicalPath (X i) p q B→|inner ℝ (W i q-W i p) n|≤B+δ := by
  intro Z X W
  obtain ⟨D,C,pos,_,bounds⟩:=every_true_original_end_companion_has_a_uniform_additive_bound_for_all_unrestricted_original_paths_including_those_crossing_the_topology_core s K Y R law kc
  have van(b:ℝ):Tendsto (fun i=>a i*b) atTop (𝓝 0):=by simpa only [zero_mul] using sh.mul_const b
  refine ⟨D,pos,?_⟩
  intro δ dp
  filter_upwards [(van C).eventually_lt_const dp] with i err n unit p q pp qq B path
  have scale(u v:s.carrier):dist (Z u) (Z v)=(a i)⁻¹*dist (X i u) (X i v):=by
    change dist (Z u) (Z v)=(a i)⁻¹*dist (a i • Z u) (a i • Z v)
    rw [dist_smul₀,Real.norm_of_nonneg (ap i).le,←mul_assoc,inv_mul_cancel₀ (ap i).ne',one_mul]
  have raw:=bounds n unit p q pp qq _ (path.of_dist_scale (inv_pos.mpr (ap i)) scale)
  change |inner ℝ (a i • coordinateToEuclidean (Y q)-a i • coordinateToEuclidean (Y p)) n|≤B+δ
  rw [←smul_sub,real_inner_smul_left,abs_mul,abs_of_pos (ap i)]
  apply (mul_le_mul_of_nonneg_left raw (ap i).le).trans
  change a i*((a i)⁻¹*B+C)≤B+δ
  rw [mul_add,←mul_assoc,mul_inv_cancel₀ (ap i).ne',one_mul]
  linarith only [err]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_unscaled_exterior_threshold_is_enough_for_the_uniform_scaled_end_companion_path_bound_with_vanishing_error
