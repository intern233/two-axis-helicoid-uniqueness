import TwoAxisHelicoid.PaperWithinAnyFamilyOfUniformlyFlatteningPhysicalFiveTurnStripsFailureOfACommonDecayRateSelectsActualMovingPeaksWithTheirOwnMaterialScaleAndSeamCosts
import TwoAxisHelicoid.PaperPhysicalGaussPeaksCannotEscapeOnMovingFiveTurnMinimalHalfStripsMeasuredAtTheirOwnInnerRadiiAndPeakScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff

theorem uniform_subcritical_cartesian_slope_decay_for_all_uniformly_flattening_actual_minimal_five_turn_strips_relative_to_each_individual_slope_and_turn_seam_charge
    {ι:Type*}(h:ι→ℂ→ℝ)(off:ι→ℂ)(R D S:ι→ℝ){β:ℝ}(bp:0<β)(slow:β≤3/4)
    (rp:∀j,0<R j)(anchor:∀j,Complex.exp (off j)=(R j:ℂ))
    (dp:∀j,0<D j)(sp:∀j,0≤S j)(sd:∀j,S j≤D j):
    let k:=2*Real.pi
    let J:=Icc (-2*k) (3*k)
    let Z:=physicalSpiralLogPoint
    let p:=fun j z=>materialCartesianSlopeOfLogHeight (h j) 1 (z+off j)
    (∀j,∀w:ℂ,0≤w.re→w.im∈J→ ContDiffAt ℝ ∞ (h j) (w+off j) ∧ coordinateMeanCurvature (logarithmicGraph (h j)) (w+off j)=0 ∧ ‖p j w‖≤1/3 ∧ ‖p j w‖≤D j) →
    (∀v>0,∃T≥0,∀j,∀y≥T,∀t∈J,‖p j (Z y t)‖≤v) →
    (∀j,∀y≥0,∀t∈Icc (-2*k) (2*k),‖p j (Z y (t+k))-p j (Z y t)‖≤S j*Real.exp (-(3/4)*y)) →
    ∃L>0,∀j,∀y≥0,∀t∈J,‖p j (Z y t)‖≤L*D j*Real.exp (-(β*y)):=by
  intro k J Z p data flat jump
  classical
  cases isEmpty_or_nonempty ι with
  | inl v => exact ⟨1,one_pos,fun j=>False.elim (v.false j)⟩
  | inr filled =>
    let P:=fun j y t=>p j (Z y t)
    let A:Set ℝ:={v|∃j y,0≤y ∧ ∃t∈J,v=(‖P j y t‖/D j)*Real.exp (β*y)}
    suffices cap:BddAbove A by
      obtain ⟨L,al⟩:=cap
      refine ⟨max 1 L,lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
      intro j y hy t ht
      have above:=al (show (‖P j y t‖/D j)*Real.exp (β*y)∈A from ⟨j,y,hy,t,ht,rfl⟩)
      have u:=(le_div_iff₀ (Real.exp_pos _)).mpr (above.trans (le_max_right 1 L))
      have v:=(div_le_iff₀ (dp j)).mp u
      rw [Real.exp_neg,←div_eq_mul_inv];convert v using 1;ring
    by_contra bad
    have zx (y t:ℝ):(Z y t).re=y ∧ (Z y t).im=t:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
    have size (j:ι)(y:ℝ)(hy:0≤y)(t:ℝ)(ht:t∈J):‖P j y t‖≤D j:=(data j (Z y t) (by rwa [(zx y t).1]) (by rwa [(zx y t).2])).2.2.2
    have kp:0<k:=by dsimp [k];positivity
    obtain ⟨j,x,b,xb,xt,bt,seamt,upper,marks⟩:=failure_of_a_radial_bound_relative_to_each_members_own_physical_charge_selects_joint_subcritical_peaks_whose_actual_unnormalized_slopes_go_to_zero filled.some P D S kp bp slow dp sp sd size flat jump bad
    apply normalized_subcritical_gauss_peaks_cannot_escape_on_a_moving_family_of_actual_minimal_five_turn_spirals_centered_at_their_own_positive_inner_radii (fun i=>h (j i)) (fun i=>off (j i)) (fun i=>R (j i)) x b (fun i=>S (j i)) bp slow (fun i=>rp _) (fun i=>anchor _) (fun i=>sp _) (fun i=>(xb i).2) xt bt seamt
    · intro i w hw ang
      have d:=data (j i) w hw ang
      exact ⟨d.1,d.2.1,d.2.2.1⟩
    · intro i v vp
      obtain ⟨T,tp,yt⟩:=flat v vp
      exact ⟨T,tp,yt (j i)⟩
    · exact fun i=>jump (j i)
    · exact upper
    · exact marks
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_subcritical_cartesian_slope_decay_for_all_uniformly_flattening_actual_minimal_five_turn_strips_relative_to_each_individual_slope_and_turn_seam_charge
