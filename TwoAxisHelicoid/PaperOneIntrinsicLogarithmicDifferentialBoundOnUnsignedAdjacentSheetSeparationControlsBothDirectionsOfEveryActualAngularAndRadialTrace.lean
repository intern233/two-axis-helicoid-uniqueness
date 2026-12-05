import TwoAxisHelicoid.PaperBothOrientedAdjacentSheetPairsInAConicalWindowComeFromOneGeometricMinimalGraphWithItsOriginalUnsignedMeanCurvature
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function
open scoped ContDiff
def cmStartAngle (d : Bool) (P t : ℝ) : ℝ := if d then t else -t-P
def cmTurnDifference (d : Bool) (P : ℝ) (h : ℂ→ℝ) (x t : ℝ) :=
  cmOrientedHeight d h ⟨x,t⟩ - cmOrientedHeight d h ⟨x,t+P⟩

theorem cm_turn_difference_eval (d : Bool) (P : ℝ) (h : ℂ→ℝ) (x t : ℝ) :
    cmTurnDifference d P h x t = cmRawSeparation P h ⟨x,cmStartAngle d P t⟩ := by
  have e : (⟨x,t⟩:ℂ)+⟨0,P⟩=⟨x,t+P⟩ := by apply Complex.ext <;> simp
  rw [cmTurnDifference,←e,cm_oriented_actual_separation]
  congr 1
  cases d <;> apply Complex.ext <;> simp [cmStartAngle,cmSeparationBase]

theorem cm_horizontal_log_coordinate_has_unit_speed (s x : ℝ) :
    HasDerivAt (fun y:ℝ => (⟨y,s⟩:ℂ)) 1 x := by
  rw [show (fun y:ℝ => (⟨y,s⟩:ℂ))=(fun y:ℝ => (y:ℂ)+(s:ℂ)*I) by funext y;apply Complex.ext <;> simp]
  simpa using (ofRealCLM.hasDerivAt (x:=x)).add_const ((s:ℂ)*I)
theorem cm_vertical_log_coordinate_has_unit_speed (x s : ℝ) :
    HasDerivAt (fun y:ℝ => (⟨x,y⟩:ℂ)) I s := by
  rw [show (fun y:ℝ => (⟨x,y⟩:ℂ))=(fun y:ℝ => (x:ℂ)+(y:ℂ)*I) by funext y;apply Complex.ext <;> simp]
  simpa using (((ofRealCLM.hasDerivAt (x:=s)).mul_const I).const_add (x:ℂ))

/-- The CM bound on the norm of the differential of one positive adjacent separation supplies every required one-dimensional logarithmic derivative, including the reflected negative side. -/
theorem one_logarithmic_differential_estimate_for_the_original_adjacent_difference_controls_all_four_oriented_real_traces
    (d : Bool) {P x t : ℝ} (h : ℂ→ℝ)
    (diff : DifferentiableAt ℝ (cmRawSeparation P h) ⟨x,cmStartAngle d P t⟩)
    (rate : ‖fderiv ℝ (cmRawSeparation P h) ⟨x,cmStartAngle d P t⟩‖ ≤
      (1/8)*cmRawSeparation P h ⟨x,cmStartAngle d P t⟩) :
    DifferentiableAt ℝ (fun y=>cmTurnDifference d P h y t) x ∧
    deriv (fun y=>cmTurnDifference d P h y t) x ≤ (1/8)*cmTurnDifference d P h x t ∧
    DifferentiableAt ℝ (cmTurnDifference d P h x) t ∧
    deriv (cmTurnDifference d P h x) t ≤ (1/8)*cmTurnDifference d P h x t := by
  let w := cmRawSeparation P h
  let z : ℂ := ⟨x,cmStartAngle d P t⟩
  let D := fderiv ℝ w z
  have hrad : HasDerivAt (fun y=>cmTurnDifference d P h y t) (D 1) x := by
    simp_rw [cm_turn_difference_eval]
    exact diff.hasFDerivAt.comp_hasDerivAt x (cm_horizontal_log_coordinate_has_unit_speed _ _)
  let v : ℂ := if d then I else -I
  have va : HasDerivAt (fun y:ℝ => (⟨x,cmStartAngle d P y⟩:ℂ)) v t := by
    cases d
    · have f := (cm_vertical_log_coordinate_has_unit_speed x (-t-P)).scomp t ((hasDerivAt_id t).neg.sub_const P)
      simpa [v,cmStartAngle,Function.comp_def] using f
    · exact cm_vertical_log_coordinate_has_unit_speed _ _
  have hang : HasDerivAt (cmTurnDifference d P h x) (D v) t := by
    change HasDerivAt (fun y=>cmTurnDifference d P h x y) (D v) t
    simp_rw [cm_turn_difference_eval]
    exact diff.hasFDerivAt.comp_hasDerivAt t va
  have unit : ‖v‖=1 := by cases d <;> simp [v]
  have estimate (k:ℂ) (uk:‖k‖=1) : D k ≤ (1/8)*cmTurnDifference d P h x t := by
    rw [cm_turn_difference_eval]
    have e := D.le_opNorm k
    rw [uk,mul_one,Real.norm_eq_abs] at e
    exact (le_abs_self _).trans (e.trans rate)
  exact ⟨hrad.differentiableAt,hrad.deriv ▸ estimate 1 norm_one,hang.differentiableAt,hang.deriv ▸ estimate v unit⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.one_logarithmic_differential_estimate_for_the_original_adjacent_difference_controls_all_four_oriented_real_traces
