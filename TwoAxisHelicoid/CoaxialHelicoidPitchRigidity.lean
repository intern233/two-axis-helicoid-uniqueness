import TwoAxisHelicoid.HelicoidAsymptoticLines
import TwoAxisHelicoid.RulingDistanceIdentifiesPitch

namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped Topology

theorem spatial_rulings_in_cartesian_coordinates (α b : ℝ) :
    range (axisRuledHelicoid I α b)=range (cartesianHelicoidRuling α (-(α*b))) := by
  have same (r z : ℝ) : axisRuledHelicoid I α b ⟨r,z⟩=cartesianHelicoidRuling α (-(α*b)) (r,z) := by
    rw [axisRuledHelicoid_ruling]
    change ![r*Real.cos (α*(z-b)),r*Real.sin (α*(z-b)),z]=
      ![r*Real.cos (α*z+ -(α*b)),r*Real.sin (α*z+ -(α*b)),z]
    rw [mul_sub,sub_eq_add_neg]
  apply Subset.antisymm
  · rintro _ ⟨⟨r,z⟩,rfl⟩
    exact ⟨(r,z),(same r z).symm⟩
  · rintro _ ⟨⟨r,z⟩,rfl⟩
    exact ⟨⟨r,z⟩,same r z⟩

private theorem ruling_distances_of_spatial_asymptote {α δ : ℝ} {S : Set (Fin 3 → ℝ)}
    (approach : ApproachesSetAtInfinity (range (cartesianHelicoidRuling α δ)) S) (z : ℝ) :
    Tendsto (fun n : ℕ => infDist (cartesianHelicoidRuling α δ ((n:ℝ)+1,z)) S) atTop (𝓝 0) := by
  let θ := α*z+δ
  let W : Fin 3 → ℝ := ![Real.cos θ,Real.sin θ,0]
  let B : Fin 3 → ℝ := ![0,0,z]
  have non : W≠0 := by
    intro eq
    have c : Real.cos θ=0 := congrFun eq 0
    have s : Real.sin θ=0 := congrFun eq 1
    have unit := Real.sin_sq_add_cos_sq θ
    rw [s,c] at unit
    norm_num at unit
  have ray (n : ℕ) : cartesianHelicoidRuling α δ ((n:ℝ)+1,z)=B+((n:ℝ)+1) • W := by
    ext j
    fin_cases j <;> simp [cartesianHelicoidRuling,B,W,θ]
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨R,all⟩ := approach ε pos
  filter_upwards [(affine_ray_norm_tendsto_atTop B W non).eventually_ge_atTop R] with n far
  obtain ⟨y,hy,close⟩ := all _ (mem_range_self ((n:ℝ)+1,z)) (by rwa [ray])
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg infDist_nonneg] using (infDist_le_dist_of_mem hy).trans_lt close

/-- One-sided vanishing distance between coaxial helicoids determines
their signed angular speeds. The displacement in height changes the
ruling phase by an integer multiple of π. This requires no curvature
or normal convergence. The speeds are allowed to vanish. -/
theorem coaxial_helicoid_asymptotes_have_same_pitch {α β b : ℝ}
    (asymptotic : ApproachesSetAtInfinity (range (axisRuledHelicoid I α b))
      (range (axisRuledHelicoid I β 0))) :
    α=β ∧ Real.sin (α*b)=0 := by
  rw [spatial_rulings_in_cartesian_coordinates,spatial_rulings_in_cartesian_coordinates,
    mul_zero,neg_zero] at asymptotic
  obtain ⟨speed,phase⟩ := pitch_and_phase_of_ruling_distances (ruling_distances_of_spatial_asymptote asymptotic)
  exact ⟨speed,by simpa only [sub_zero,Real.sin_neg,neg_eq_zero] using phase⟩

/-- The same identification uses a spatial end as the intermediate
set, for example a graph-ended physical immersion with two measured
descriptions of its asymptotic helicoid. -/
theorem coaxial_pitch_and_phase_of_common_end {S : Set (Fin 3 → ℝ)} {α β b : ℝ}
    (fromFirst : ApproachesSetAtInfinity (range (axisRuledHelicoid I α b)) S)
    (toSecond : ApproachesSetAtInfinity S (range (axisRuledHelicoid I β 0))) :
    α=β ∧ Real.sin (α*b)=0 :=
  coaxial_helicoid_asymptotes_have_same_pitch (fromFirst.trans toSecond)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.spatial_rulings_in_cartesian_coordinates
#print axioms TwoAxisHelicoid.coaxial_helicoid_asymptotes_have_same_pitch
#print axioms TwoAxisHelicoid.coaxial_pitch_and_phase_of_common_end
