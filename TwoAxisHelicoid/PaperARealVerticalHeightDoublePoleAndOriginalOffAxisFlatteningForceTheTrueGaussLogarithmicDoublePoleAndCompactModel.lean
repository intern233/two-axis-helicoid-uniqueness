import TwoAxisHelicoid.PaperALowCylindricalConnectionToZeroForcesOneOrientedNormalSignOnTheEntirePositiveSideOfTheGenuineExteriorHeightCoordinate
import TwoAxisHelicoid.PaperEveryFarLowPointOfTheEmbeddedVerticalTwoAxisEndReachesOriginalHeightZeroWithTransverseOrientedNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- The actual simple vertical height pole together with original off-axis
flattening forces the genuine logarithmic Gauss double pole, including its
compact Weierstrass model, in the specified chart of the physical puncture. -/
theorem a_genuine_simple_vertical_height_pole_and_original_off_axis_flattening_force_the_actual_gauss_double_pole_and_compact_model
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3 → E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)(vertical:x3Axis⊆M)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖ → κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) e3 • e3‖ → ‖N y-e3‖<ε ∨ ‖N y+e3‖<ε):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → 
    ∀W:ℂ → ℂ,MeromorphicAt W 0 → meromorphicOrderAt W 0=(-1:ℤ) → 
    (∀ᶠ z in 𝓝[≠] (0:ℂ),(W z).re=(E.coord.symm z:E3) 2) → 
    let F:=fun p:M=>WithLp.ofLp (p:E3)
    let Y:=F ∘ E.coord.symm
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=(-2:ℤ) ∧
      Nonempty (CompactDoublePoleModel F):=by
  let _:=T
  intro E atlas W mer ord re F Y
  have line(t:ℝ):t • e3∈s.image:=by
    rw [hs]
    apply vertical
    refine ⟨t,?_⟩
    apply PiLp.ext;intro i;fin_cases i <;> simp [e3]
  obtain ⟨P,cp,square,escape,B,bp,η,ep,connected⟩:=the_vertical_physical_surface_has_regular_zero_height_connections_in_its_actual_horizontal_cylinders s hs normal line tilt
  let h:=fun q:M=>(q:E3) 2
  let n:=fun q:M=>(N (q:E3)) 2
  have nc:Continuous n:=(_root_.PiLp.continuous_apply 2 _ (2:Fin 3)).comp (normal.continuous.comp_continuous continuous_subtype_val (fun p:M=>p.property))
  have value:∀ᶠ z in 𝓝[≠] (0:ℂ),(E.coord.symm z:E3) 2=(W z).re+0:=re.mono (fun _ t=>by simpa using t.symm)
  obtain ⟨b,axis,finish⟩:=paper_original_end_gauss_pole_of_half_height_normal_cone ⟨s,hs⟩ normal hT vertical E atlas W 0 mer ord value
  let H:=fun z:ℂ=>W z-I*(b/2:ℝ)
  have kernel:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).im=0 → P (E.coord.symm z)=0:=by
    filter_upwards [axis] with z az hit
    obtain ⟨x,y⟩:=az.mp hit
    have sz:=square (E.coord.symm z)
    change (E.coord.symm z:E3) 0=0 at x
    change (E.coord.symm z:E3) 1=0 at y
    rw [x,y] at sz
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P (E.coord.symm z))])
  obtain ⟨direct,D,dp,sign⟩:=actual_connected_low_cylinders_and_a_true_physical_height_pole_determine_the_normal_sign_on_its_whole_upper_side E P cp h n nc ep connected escape W b mer ord re kernel
  apply finish direct true D η⁻¹ dp.le (inv_nonneg.mpr ep.le)
  filter_upwards [sign] with z sg side wrong
  let q:=E.coord.symm z
  have estimate:‖P q‖≤D+η⁻¹*|h q|:=by
    by_cases far:D≤‖P q‖
    · have high:¬|h q|≤η*‖P q‖:=by
        intro low
        have good:=sg far low side
        cases direct <;> exact (not_lt_of_ge wrong good)
      have ge:‖P q‖≤|h q|/η:=(le_div_iff₀ ep).mpr (by rw [mul_comm];exact (lt_of_not_ge high).le)
      rw [div_eq_inv_mul] at ge
      linarith
    · exact (le_of_not_ge far).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ep.le) (abs_nonneg _)))
  change (E.coord.symm z:E3) 0*(E.coord.symm z:E3) 0+(E.coord.symm z:E3) 1*(E.coord.symm z:E3) 1≤(D+η⁻¹*|h q|)^2
  rw [←sq,←sq,←square]
  exact pow_le_pow_left₀ (norm_nonneg _) estimate 2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_simple_vertical_height_pole_and_original_off_axis_flattening_force_the_actual_gauss_double_pole_and_compact_model
