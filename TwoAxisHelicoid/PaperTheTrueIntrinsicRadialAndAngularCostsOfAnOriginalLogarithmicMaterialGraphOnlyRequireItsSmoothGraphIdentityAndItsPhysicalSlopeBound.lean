import TwoAxisHelicoid.PaperShortRadialStepsInLogarithmicCoordinatesGiveALinearIntrinsicDistanceBoundUniformInTheTotalLogarithmicRadialRange
import TwoAxisHelicoid.PaperOneSingleOriginalMinimalGraphInAnActualConcaveConeAlreadyForcesFasterThanRadiusSquaredTimesLogRadiusPhysicalAreaOnOneSideOfItsCentralCut
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Manifold Bundle Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- Straight physical rays have intrinsic cost proportional to the physical radius increment, including arbitrarily large ratios of the endpoint radii. A circle has the ordinary physical arclength cost with the same slope factor. -/
theorem radial_and_circular_travel_on_an_original_logarithmic_material_graph_with_controlled_cartesian_slope_have_linear_true_intrinsic_cost
    {s : PaperSurface} {U : Set ℂ} {h : ℂ→ℝ} {φ : ℂ→s.carrier} (op : IsOpen U)
    (smooth : ∀z∈U,ContDiffAt ℝ ∞ h z) (gradient : ∀z∈U,fderiv ℝ h z 1 ^ 2 + fderiv ℝ h z I ^ 2 ≤ Real.exp (2*z.re)/4) {p : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    (orth : ∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (graph : ∀z∈U,E (s.position (φ z)-s.position p)=logarithmicGraph h z) :
    (∀ a b t : ℝ, a ≤ b → (∀x∈Icc a b,(⟨x,t⟩:ℂ)∈U) →
      riemannianEDistOf s.physicalInducedMetric (φ ⟨a,t⟩) (φ ⟨b,t⟩) ≤ ENNReal.ofReal (2*Real.exp 1*(Real.exp b-Real.exp a))) ∧
    (∀ x a b : ℝ, a ≤ b → (∀t∈Icc a b,(⟨x,t⟩:ℂ)∈U) →
      riemannianEDistOf s.physicalInducedMetric (φ ⟨x,a⟩) (φ ⟨x,b⟩) ≤ ENNReal.ofReal (2*Real.exp x*(b-a))) := by
  let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
  have slope : ∀z∈U,‖utsMgSlope h z‖ ≤ 1 := by
    intro z hz
    rw [uts_mg_slope_norm,Real.exp_neg]
    have sq : ‖utsMgGrad h z‖^2 = fderiv ℝ h z 1 ^2+fderiv ℝ h z I ^2 := by rw [Complex.sq_norm,Complex.normSq_apply];simp only [utsMgGrad,pow_two]
    have gr := gradient z hz
    rw [show 2*z.re=z.re+z.re by ring,Real.exp_add] at gr
    have bd : ‖utsMgGrad h z‖ ≤ Real.exp z.re := by nlinarith only [sq,gr,Real.exp_pos z.re,norm_nonneg (utsMgGrad h z)]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by simpa using bd)
  have seg {z w : ℂ} (inside : ∀j∈Icc (0:ℝ) 1,z+(j:ℂ)*(w-z)∈U) :=
    (pstar_surface_log_graph_segment_dist s.physicalInducedMetric s.closedEmbedding.isEmbedding s.smooth (fun _ _ _ => rfl) s.regular_charts p orth op smooth graph (by norm_num : 0 ≤ (1:ℝ)) inside (fun j hj=>slope _ (inside j hj))).2
  constructor
  · intro a b t ab all
    apply local_unit_logarithmic_steps_with_their_true_polar_length_cost_give_a_global_intrinsic_radial_distance_linear_in_physical_radius (f:=fun x=>φ ⟨x,t⟩) (riemannianEDistOf_self _) (riemannianEDistOf_triangle _) ab (by norm_num)
    intro x y ax xy yb _
    have eq (j:ℝ) : (⟨x,t⟩:ℂ)+(j:ℂ)*((⟨y,t⟩:ℂ)-⟨x,t⟩)=⟨x+j*(y-x),t⟩ := by apply Complex.ext <;> simp
    have hseg (j:ℝ) (hj:j∈Icc (0:ℝ) 1) : (⟨x,t⟩:ℂ)+(j:ℂ)*((⟨y,t⟩:ℂ)-⟨x,t⟩)∈U := by
      rw [eq]
      apply all
      exact ⟨by nlinarith only [ax,mul_nonneg hj.1 (sub_nonneg.mpr xy)],by nlinarith only [yb,mul_le_mul_of_nonneg_right hj.2 (sub_nonneg.mpr xy)]⟩
    have d : (⟨y,t⟩:ℂ)-⟨x,t⟩=((y-x:ℝ):ℂ) := by apply Complex.ext <;> simp
    simpa only [d,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr xy),max_eq_right (Real.exp_le_exp.mpr xy),one_add_one_eq_two] using seg hseg
  · intro x a b ab all
    have eq (j:ℝ) : (⟨x,a⟩:ℂ)+(j:ℂ)*((⟨x,b⟩:ℂ)-⟨x,a⟩)=⟨x,a+j*(b-a)⟩ := by apply Complex.ext <;> simp
    have hseg (j:ℝ) (hj:j∈Icc (0:ℝ) 1) : (⟨x,a⟩:ℂ)+(j:ℂ)*((⟨x,b⟩:ℂ)-⟨x,a⟩)∈U := by
      rw [eq]
      exact all _ ⟨by nlinarith only [mul_nonneg hj.1 (sub_nonneg.mpr ab)],by nlinarith only [mul_le_mul_of_nonneg_right hj.2 (sub_nonneg.mpr ab)]⟩
    have d : (⟨x,b⟩:ℂ)-⟨x,a⟩=((b-a:ℝ):ℂ)*I := by apply Complex.ext <;> simp
    simpa only [d,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab),max_self,one_add_one_eq_two] using seg hseg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_and_circular_travel_on_an_original_logarithmic_material_graph_with_controlled_cartesian_slope_have_linear_true_intrinsic_cost
