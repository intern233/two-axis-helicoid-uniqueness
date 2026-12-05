import TwoAxisHelicoid.PaperAnySublinearPhysicalHeightWouldForceUniformFlatteningOfTheEntireUnmarkedEndAndVanishingCurvatureRadiusProduct
import TwoAxisHelicoid.PaperEveryUnmarkedMinimalPuncturedTorusApproachesEveryPhysicalNormalEquatorArbitrarilyFarOut
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- No physical height function on the original surface is sublinear in
extrinsic radius. This conclusion has no conformal filling, curvature,
normal, or axis hypothesis. -/
theorem every_physical_direction_on_an_original_unmarked_surface_has_positive_conical_width_arbitrarily_far_out
    (s : PaperSurface) {m : E3} (unit : ‖m‖ = 1) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ δ > 0, ∀ B : ℝ, ∃ q : s.carrier, B ≤ ‖X q‖ ∧ δ*‖X q‖ < |inner ℝ (X q) m| := by
  intro X
  by_contra! small
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal raw
  obtain ⟨T,hT⟩ := geometric_unit_normal_has_induced_atlas raw normal
  obtain ⟨B,_,flat⟩ := sublinear_height_of_an_unmarked_original_surface_forces_uniform_normal_and_curvature_flattening_at_infinity
    s normal unit small (show (0:ℝ)<1/4 by norm_num)
  obtain ⟨q,qfar,qtilt⟩ := every_unmarked_original_minimal_punctured_torus_has_arbitrarily_far_normals_near_each_equator
    s rfl normal hT m unit B (1/4) (by norm_num)
  change |inner ℝ m (N (X q))| < 1/4 at qtilt
  have self : inner ℝ m m = 1 := by simp [unit]
  rcases (flat q qfar.le).2 with plus | minus
  · have cs := abs_real_inner_le_norm m (N (X q)-m)
    rw [inner_sub_right,self,unit,one_mul] at cs
    linarith only [(abs_lt.mp qtilt).2,(neg_le_abs (inner ℝ m (N (X q))-1)).trans cs,plus]
  · have cs := abs_real_inner_le_norm m (N (X q)+m)
    rw [inner_add_right,self,unit,one_mul] at cs
    linarith only [(abs_lt.mp qtilt).1,(le_abs_self (inner ℝ m (N (X q))+1)).trans cs,minus]

/-- A single positive opening works in all spatial directions, although
the witnessing material points can depend on the chosen direction and
on how far out they must lie. -/
theorem the_far_end_of_every_original_surface_has_a_uniform_positive_conical_width_in_all_spatial_directions
    (s : PaperSurface) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ δ > 0, ∀ m : E3, ‖m‖ = 1 → ∀ B : ℝ, ∃ q : s.carrier,
      B ≤ ‖X q‖ ∧ δ*‖X q‖ < |inner ℝ (X q) m| := by
  classical
  intro X
  by_contra! no
  let d := fun i : ℕ => 1/((i:ℝ)+1)
  have dp (i : ℕ) : 0 < d i := by dsimp [d];positivity
  choose m unit B narrow using fun i => no (d i) (dp i)
  obtain ⟨n,ns,k,inc,cv⟩ := (isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀ i, m i ∈ sphere (0:E3) 1 from fun i => mem_sphere_zero_iff_norm.mpr (unit i))
  obtain ⟨δ,δp,wide⟩ := every_physical_direction_on_an_original_unmarked_surface_has_positive_conical_width_arbitrarily_far_out
    s (mem_sphere_zero_iff_norm.mp ns)
  have dz : Tendsto (d ∘ k) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  obtain ⟨i,err,shift⟩ := ((dz.eventually_lt_const (half_pos δp)).and (Metric.tendsto_nhds.mp cv (δ/2) (half_pos δp))).exists
  obtain ⟨q,far,large⟩ := wide (B (k i))
  have cs := abs_real_inner_le_norm (X q) (n-m (k i))
  have diff : ‖n-m (k i)‖ < δ/2 := by
    change dist ((m ∘ k) i) n < δ/2 at shift
    rw [dist_comm,dist_eq_norm] at shift
    exact shift
  have cap := narrow (k i) q far
  change d (k i) < δ/2 at err
  have normq := norm_nonneg (X q)
  have weak : |inner ℝ (X q) n| ≤ (d (k i)+‖n-m (k i)‖)*‖X q‖ := by
    calc
      _ = |inner ℝ (X q) (m (k i))+inner ℝ (X q) (n-m (k i))| := by rw [inner_sub_right];congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ d (k i)*‖X q‖+‖X q‖*‖n-m (k i)‖ := add_le_add cap cs
      _ = _ := by ring
  have coef : d (k i)+‖n-m (k i)‖ ≤ δ := by linarith
  exact large.not_ge (weak.trans (mul_le_mul_of_nonneg_right coef normq))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_physical_direction_on_an_original_unmarked_surface_has_positive_conical_width_arbitrarily_far_out
#print axioms TwoAxisHelicoid.Paper.the_far_end_of_every_original_surface_has_a_uniform_positive_conical_width_in_all_spatial_directions
