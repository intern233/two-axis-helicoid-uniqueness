import TwoAxisHelicoid.PaperTheTruePhysicalAreaOfAnyInjectedSmoothLogarithmicSectorPatchOnAnOriginalSurfaceDominatesItsPolarAreaOnArbitraryOpenDomains
import TwoAxisHelicoid.PaperAnOrderedMinimalMultigraphInAConcaveTruncatedConeHasArbitrarilyLargeLogarithmicAngularGrowthUniformlyOnInteriorRadialBands
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
/-- The positive side of the actual conical arm past the full central turn. -/
def actualOffSlitConeArm {T P Q H : ℝ} (g : CMOrderedConicalWindow T P Q H) : Set ℂ :=
  {z | T/4 < z.re ∧ z.re < 3*T/4 ∧ P < z.im ∧ z.im+P < g.width z.re}
/-- The component is determined by one explicitly located point, independent of the requested area coefficient. Its lower bound follows from the PDE on the actual cone window. -/
theorem the_true_rescaled_area_of_one_connected_off_slit_material_component_of_an_ordered_minimal_cone_arm_exceeds_every_fixed_multiple_of_radius_squared_times_log_radius
    {P Q H K : ℝ} (pp : 0 < P) (qp : 0 < Q) (h0 : 0 ≤ H) (kp : 0 < K) :
    ∀ᶠ T : ℝ in atTop, ∀ (g : CMOrderedConicalWindow T P Q H)
    {s : PaperSurface} {a : ℝ} (_ap : 0 < a) {p : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {φ : ℂ → s.carrier} (_inj : InjOn φ (actualOffSlitConeArm g))
    (_sm : ∀ z ∈ actualOffSlitConeArm g, ContDiffAt ℝ ∞ (g.v true) z)
    (_orthogonal : ∀ v w, E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph : ∀ z ∈ actualOffSlitConeArm g, E (a • s.position (φ z)-a • s.position p)=logarithmicGraph (g.v true) z),
    let R := Real.exp (T/2)
    let center : ℂ := ⟨T/2 - Real.log 2/2, P+1⟩
    ENNReal.ofReal (K*R^2*Real.log R) ≤ (ENNReal.ofReal a)^2 *
      s.physicalRiemannianArea (connectedComponentIn (φ '' actualOffSlitConeArm g) (φ center)) := by
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := 2*K/Real.log 2
  have cp : 0 < c := div_pos (by positivity) ln2
  obtain ⟨n,hn⟩ := exists_nat_gt (3*(c+1))
  have grown := the_first_side_wall_of_an_ordered_minimal_graph_in_a_truncated_cone_requires_arbitrarily_many_times_log_radius_of_angular_travel pp qp h0 n (a:=1/3) (b:=2/3) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [grown,eventually_gt_atTop (6*Real.log 2),eventually_gt_atTop (1/c),eventually_gt_atTop (2*P)] with T wide big bigc bigp
  intro g s a ap p E φ inj sm orth graph
  let R := Real.exp (T/2)
  let U : Set ℂ := {z | T/2-Real.log 2<z.re ∧ z.re<T/2 ∧ P<z.im ∧ z.im<P+c*T}
  have tp : 0 < T := by linarith only [big,ln2]
  have sub : U ⊆ actualOffSlitConeArm g := by
    intro z hz
    obtain ⟨l,h,j,k⟩ := hz
    have band : z.re ∈ Icc ((1/3)*T) ((2/3)*T) := ⟨by linarith,by linarith⟩
    have low := wide g z.re band
    refine ⟨by linarith,by linarith,j,?_⟩
    have e := mul_le_mul_of_nonneg_left band.1 (Nat.cast_nonneg n)
    nlinarith only [e,low,mul_lt_mul_of_pos_right hn tp,bigp,k]
  have op : IsOpen U := (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have cv : Convex ℝ U := by
    have e : U = (reCLM ⁻¹' Ioo (T/2-Real.log 2) (T/2)) ∩ (imCLM ⁻¹' Ioo P (P+c*T)) := by ext z; change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _ ∧ _;tauto
    rw [e]
    exact ((convex_Ioo _ _).linear_preimage reCLM.toLinearMap).inter ((convex_Ioo _ _).linear_preimage imCLM.toLinearMap)
  have cont : ContinuousOn φ U := by
    apply s.closedEmbedding.isEmbedding.continuousOn_iff.mpr
    let F := fun z : ℂ => a⁻¹ • (E.symm (logarithmicGraph (g.v true) z) + a • s.position p)
    have cf : ContinuousOn F U := by
      intro z hz
      have cG := (logarithmicGraph_contDiffAt (sm z (sub hz))).continuousAt
      exact ((continuousAt_const (y:=a⁻¹)).smul ((E.symm.continuous.continuousAt.comp cG).add (continuousAt_const (y:=a • s.position p)))).continuousWithinAt
    apply cf.congr
    intro z hz
    have e := congrArg E.symm (graph z (sub hz))
    rw [E.symm_apply_apply] at e
    dsimp only [F,Function.comp_apply]
    rw [←e,sub_add_cancel,inv_smul_smul₀ ap.ne']
  have c0 : (⟨T/2-Real.log 2/2,P+1⟩:ℂ) ∈ U := by
    change _ < _ ∧ _ < _ ∧ _ < _ ∧ _ < _
    have ct := (div_lt_iff₀ cp).mp bigc
    exact ⟨by dsimp; linarith only [ln2],by dsimp; linarith only [ln2],by dsimp;linarith,by dsimp;linarith only [ct]⟩
  have connected := (cv.isPreconnected.image φ cont).subset_connectedComponentIn (mem_image_of_mem φ c0) (image_mono (f:=φ) sub)
  have rad : ∀z∈U,R/2 ≤ Real.exp z.re := by
    intro z hz
    have lo : T/2-Real.log 2 < z.re := hz.1
    have e:=Real.exp_le_exp.mpr lo.le
    rwa [Real.exp_sub,Real.exp_log (by norm_num : 0 < (2:ℝ))] at e
  have area := an_injected_smooth_logarithmic_patch_on_any_open_domain_of_an_original_surface_has_true_rescaled_area_at_least_its_lebesgue_area_times_the_squared_inner_radius ap op (inj.mono sub) (fun z hz=>sm z (sub hz)) orth (fun z hz=>graph z (sub hz)) (half_pos (Real.exp_pos _)) rad
  have vol : volume U=ENNReal.ofReal (Real.log 2)*ENNReal.ofReal (c*T) := by
    rw [show volume U=_ from log_rectangle_volume _ _ _ _];ring_nf
  rw [vol,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) ln2.le)] at area
  have alg : (R/2)^2*Real.log 2*(c*T)=K*R^2*Real.log R := by
    rw [show Real.log R=T/2 from Real.log_exp _]
    dsimp only [c]
    field_simp [ln2.ne']
  rw [alg] at area
  exact area.trans (mul_le_mul_of_nonneg_left (measure_mono connected) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_rescaled_area_of_one_connected_off_slit_material_component_of_an_ordered_minimal_cone_arm_exceeds_every_fixed_multiple_of_radius_squared_times_log_radius
