import TwoAxisHelicoid.PaperAClosedHalfspaceCurvatureBoundOnTheActualPointedPlaneControlsAllOriginalMarksInEveryFixedSpatialBallAndASlightlyLargerHalfspace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Return the closed-halfspace curvature test to the preceding physical units,
with exactly the center and curvature scale of the given blowup. It applies to
every material point and permits a small negative height in these units. -/
theorem a_pointed_halfspace_radial_bound_supplies_the_true_original_positive_first_crossing_input_at_every_bounded_multiple_of_the_same_curvature_length
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    {a c:ℕ→ℝ}(ap:∀i,0<a i)(cp:∀i,0<c i)(q:ℕ→s.carrier)
    {F:ℂ→E3}{k:ℂ→ℝ}:
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    let b:=fun i=>a i*c i
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let μ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    range F=materialSetTrace l (fun i=>range (Z i)) →
    (∀(u:ℂ)(v:ℕ→s.carrier),Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F u)) →
       Tendsto (fun i=>μ i (v i)) (l:Filter ℕ) (𝓝 (k u))) →
    ∀{n:E3}{C:ℝ},(∀u:ℂ,0≤ inner ℝ (F u) n→(1+‖F u‖)*k u≤C) →
    ∀R:ℝ,∀ε>0,∃η>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,
      let d:=dist (W i w) (W i (q i))
      d*c i≤R → -η/c i≤ inner ℝ (W i w-W i (q i)) n →
      ((c i)⁻¹+d)*κ i w≤C+ε := by
  intro X W κ b Z μ trace cv n C bound R ε ep
  obtain ⟨η,pos,near⟩:=a_closed_signed_halfspace_product_bound_on_an_actual_pointed_plane_controls_all_original_material_in_a_slightly_enlarged_halfspace_on_each_fixed_spatial_window (q 0) l finer trace cv (R:=R) ep (fun u _ h=>bound u h)
  refine ⟨η,pos,?_⟩
  filter_upwards [near] with i reg w d radius angle
  have ci:=cp i
  have bi:0<b i:=mul_pos (ap i) ci
  have eq:Z i w=c i • (W i w-W i (q i)):=by simp only [Z,W,←smul_sub,smul_smul,b,mul_comm (c i) (a i)]
  have rad:‖Z i w‖=d*c i:=by rw [eq,norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm]
  have height:inner ℝ (Z i w) n=(inner ℝ (W i w-W i (q i)) n)*c i:=by rw [eq,real_inner_smul_left,mul_comm]
  have curve:μ i w=κ i w/c i:=by
    have h:=positive_surface_dilation_curvature s.regular_charts s.minimal bi 0 w
    have h':=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 w
    simp only [sub_zero] at h h'
    change surfaceCurvatureScale (fun v=>b i • s.position v) w=surfaceCurvatureScale (fun v=>a i • s.position v) w/c i
    rw [h,h',div_div]
  have result:=reg w (rad ▸ radius) (by rw [zero_sub,height];exact (div_le_iff₀ ci).mp angle)
  rw [rad,curve] at result
  have alg:(1+d*c i)*(κ i w/c i)=((c i)⁻¹+d)*κ i w:=by field_simp [ci.ne']
  rwa [alg] at result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_pointed_halfspace_radial_bound_supplies_the_true_original_positive_first_crossing_input_at_every_bounded_multiple_of_the_same_curvature_length
