import TwoAxisHelicoid.PaperTheTrueOriginalEndCompanionControlsAllPhysicalPathDetoursBetweenExteriorPointsEvenWhenThePathsCrossTheTopologyCore
import TwoAxisHelicoid.PaperTheGenuineAxialHalfTurnSwapsMaterialSidesPreservesCurvatureAndShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Any unrestricted material path reaching a fixed original spatial ball has
to cross an exterior sphere on which the true companion is bounded. The
additive error of the resulting absolute height estimate vanishes on shrinking. -/
theorem any_short_path_from_a_macroscopic_original_point_to_a_fixed_unscaled_material_ball_bounds_its_absolute_scaled_end_companion_height
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {K:Set s.carrier}{Y R:s.carrier→Fin 3→ℝ}(kc:IsCompact K)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {e δ:ℝ}(ep:0<e)(dp:0<δ)(A:ℝ):
    let Z:=coordinateToEuclidean ∘ s.position
    let X:=fun i (p:s.carrier)=>a i • Z p
    let W:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    ∀ᶠ i in atTop,∀n:E3,‖n‖=1→∀p q:s.carrier,e≤‖X i p‖→‖Z q‖≤A→
      ∀B:ℝ,HasShortPhysicalPath (X i) p q B→|inner ℝ (W i p) n|≤B+δ := by
  intro Z X W
  obtain ⟨D,C,_,_,bounds⟩:=every_true_original_end_companion_has_a_uniform_additive_bound_for_all_unrestricted_original_paths_including_those_crossing_the_topology_core s K Y R law kc
  obtain ⟨_,Y₀,D₀,_,_,_,_,agree,bdd,_,_⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials s kc Y R law
  let r:=max (max D D₀) A
  have rd:D≤r:=(le_max_left _ _).trans (le_max_left _ _)
  have rd₀:D₀≤r:=(le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨P,cap⟩:=bdd r
  have van(b:ℝ):Tendsto (fun i=>a i*b) atTop (𝓝 0):=by simpa only [zero_mul] using sh.mul_const b
  filter_upwards [(van r).eventually_lt_const ep,(van (C+P)).eventually_lt_const dp] with i small err n unit p q pp qq B path
  have normZ(u:s.carrier):‖X i u‖=a i*‖Z u‖:=by rw [show X i u=a i • Z u from rfl,norm_smul,Real.norm_of_nonneg (ap i).le]
  have far:r≤‖Z p‖:=by
    rw [normZ] at pp
    by_contra! low
    linarith only [mul_le_mul_of_nonneg_left low.le (ap i).le,small,pp]
  obtain ⟨γ,k,lim,lip⟩:=path
  have xc:Continuous Z:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨j,eq⟩:=intermediate_value_univ (f:=fun t=>‖Z (γ t)‖) 1 0 (xc.norm.comp γ.continuous) (show r∈Icc ‖Z (γ 1)‖ ‖Z (γ 0)‖ from ⟨by simpa only [Path.target] using qq.trans (show A≤r from le_max_right _ _),by simpa using far⟩)
  change ‖Z (γ j)‖=r at eq
  have path₀:=short_original_physical_path_has_a_short_prefix γ k lim lip j
  have scale(u v:s.carrier):dist (Z u) (Z v)=(a i)⁻¹*dist (X i u) (X i v):=by
    change dist (Z u) (Z v)=(a i)⁻¹*dist (a i • Z u) (a i • Z v)
    rw [dist_smul₀,Real.norm_of_nonneg (ap i).le,←mul_assoc,inv_mul_cancel₀ (ap i).ne',one_mul]
  have raw:=bounds n unit p (γ j) (rd.trans far) (rd.trans eq.ge) _ (path₀.of_dist_scale (inv_pos.mpr (ap i)) scale)
  have endcap:=cap (γ j) eq.le
  rw [agree _ (rd₀.trans eq.ge)] at endcap
  have ee:|inner ℝ (coordinateToEuclidean (Y (γ j))) n|≤P:=(abs_real_inner_le_norm _ _).trans (by rw [unit,mul_one];exact endcap)
  rw [inner_sub_left] at raw
  simp only [Function.comp_apply] at raw
  have triangle:=abs_sub_le (inner ℝ (coordinateToEuclidean (Y p)) n) (inner ℝ (coordinateToEuclidean (Y (γ j))) n) 0
  rw [sub_zero,sub_zero,abs_sub_comm (inner ℝ (coordinateToEuclidean (Y p)) n)] at triangle
  have bound:|inner ℝ (coordinateToEuclidean (Y p)) n|≤(a i)⁻¹*B+(C+P):=by linarith only [triangle,ee,raw]
  change |inner ℝ (a i • coordinateToEuclidean (Y p)) n|≤B+δ
  rw [real_inner_smul_left,abs_mul,abs_of_pos (ap i)]
  apply (mul_le_mul_of_nonneg_left bound (ap i).le).trans
  rw [mul_add,←mul_assoc,mul_inv_cancel₀ (ap i).ne',one_mul]
  linarith only [err]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_short_path_from_a_macroscopic_original_point_to_a_fixed_unscaled_material_ball_bounds_its_absolute_scaled_end_companion_height
