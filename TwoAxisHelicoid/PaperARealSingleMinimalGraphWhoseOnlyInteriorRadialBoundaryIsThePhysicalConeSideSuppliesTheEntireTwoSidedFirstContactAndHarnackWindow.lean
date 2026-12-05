import TwoAxisHelicoid.PaperTheFirstAngularSideOfAnyOpenLogarithmicMaterialChartIsAttainedInItsTrueRelativeFrontierBeforeAnySpecifiedCutoff
import TwoAxisHelicoid.PaperOneIntrinsicLogarithmicDifferentialBoundOnUnsignedAdjacentSheetSeparationControlsBothDirectionsOfEveryActualAngularAndRadialTrace
import TwoAxisHelicoid.PaperFirstWallsOfTwoSidedOrderedMinimalGraphsInATruncatedConcaveConeAdvanceOnEveryProtectedRadialWindow
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology
open scoped ContDiff Topology
/-- Literal one-graph inputs on its log-coordinate domain. The graph has zero spatial mean curvature and slope at most one half. The conical boundary and central turn height bounds are in physical height units. -/
structure CMOneActualConicalGraph (T P Q : ℝ) (U : Set ℂ) (h : ℂ → ℝ) : Prop where
  isOpen : IsOpen U
  minimal : SublinearSepMinimalGraph h U
  smoothBoundary : ∀ z∈closure U, DifferentiableAt ℝ h z
  seed : ∀ x∈Ioo 0 T, (⟨x,0⟩:ℂ)∈U
  centralTurn : ∀ x∈Icc 0 T, ∀ t : ℝ, |t|≤P → (⟨x,t⟩:ℂ)∈closure U ∧ |h ⟨x,t⟩| ≤ Q*Real.exp x
  frontier : ∀ z∈frontier U, z.re∈Ioo 0 T → 2*Q*Real.exp z.re ≤ |h z|
  separation : ∀ z∈closure U, z+⟨0,P⟩∈closure U → 0 < cmRawSeparation P h z ∧ ‖fderiv ℝ (cmRawSeparation P h) z‖ ≤ (1/8)*cmRawSeparation P h z

/-- A canonical construction using the first true relative frontier point of the original open parameter chart, together with the original mean curvature equation and the differential bound for just one adjacent separation. -/
theorem one_minimal_graph_with_only_true_conical_side_boundary_supplies_the_entire_harnack_window_including_both_first_walls
    {T P Q : ℝ} (tp : 0 ≤ T) (pp : 0 < P) {U : Set ℂ} {h : ℂ→ℝ}
    (orig : CMOneActualConicalGraph T P Q U h) :
    ∃ g : CMOrderedConicalWindow T P Q (2*Q), g.v true=h ∧
      ∀ x∈Ioo 0 T, ∀ t : ℝ, |t| < g.width x → (⟨x,t⟩:ℂ)∈U := by
  classical
  have choice (x : ℝ) : ∃ b : ℝ, x∈Ioo 0 T → 0 < b ∧ b ≤ Real.exp x ∧
      (∀ t : ℝ, |t| < b → (⟨x,t⟩:ℂ)∈U) ∧
      (∀ t : ℝ, |t| ≤ b → (⟨x,t⟩:ℂ)∈closure U) ∧
      (b=Real.exp x ∨ (⟨x,b⟩:ℂ)∈frontier U ∨ (⟨x,-b⟩:ℂ)∈frontier U) := by
    by_cases hx : x∈Ioo 0 T
    · obtain ⟨b,v⟩ := the_first_angular_side_of_an_open_logarithmic_chart_is_a_true_frontier_point_unless_the_prescribed_cutoff_is_reached orig.isOpen (Real.exp_pos x) (orig.seed x hx)
      exact ⟨b,fun _=>v⟩
    · exact ⟨0,fun e=>(hx e).elim⟩
  choose b hb using choice
  have closedBoth (d : Bool) {x t B : ℝ} (tn : 0 ≤ t) (tb : t+P ≤ B) (all : ∀ θ : ℝ,|θ| ≤ B → (⟨x,θ⟩:ℂ)∈closure U) :
      let z : ℂ := ⟨x,cmStartAngle d P t⟩
      z∈closure U ∧ z+⟨0,P⟩∈closure U := by
    have tB : t≤B := by linarith
    cases d
    · change (⟨x,-t-P⟩:ℂ) ∈_ ∧ (⟨x,-t-P⟩:ℂ)+⟨0,P⟩∈_
      rw [show (⟨x,-t-P⟩:ℂ)+⟨0,P⟩=⟨x,-t⟩ by apply Complex.ext <;> simp]
      exact ⟨all _ (abs_le.mpr ⟨by linarith,by linarith⟩),all _ (by rw [abs_neg,abs_of_nonneg tn];exact tB)⟩
    · change (⟨x,t⟩:ℂ)∈_ ∧ (⟨x,t⟩:ℂ)+⟨0,P⟩∈_
      rw [show (⟨x,t⟩:ℂ)+⟨0,P⟩=⟨x,t+P⟩ by apply Complex.ext <;> simp]
      exact ⟨all _ (by rwa [abs_of_nonneg tn]),all _ (by rwa [abs_of_nonneg (add_nonneg tn pp.le)])⟩
  have estimates (d : Bool) {x t B : ℝ} (tn : 0 ≤ t) (tb : t+P ≤ B) (all : ∀ θ : ℝ,|θ|≤B → (⟨x,θ⟩:ℂ)∈closure U) :=
    let z : ℂ := ⟨x,cmStartAngle d P t⟩
    have endpoints := closedBoth d tn tb all
    have pos := orig.separation z endpoints.1 endpoints.2
    have dw : DifferentiableAt ℝ (cmRawSeparation P h) z := (orig.smoothBoundary _ endpoints.1).sub ((orig.smoothBoundary _ endpoints.2).comp z (differentiableAt_id.add_const _))
    have val : 0 < cmTurnDifference d P h x t := (cm_turn_difference_eval d P h x t).symm ▸ pos.1
    And.intro val (one_logarithmic_differential_estimate_for_the_original_adjacent_difference_controls_all_four_oriented_real_traces d h dw pos.2)
  have radial (d : Bool) {x:ℝ} (hx : x∈Icc 0 T) := estimates d (t:=0) le_rfl (by linarith : 0+P ≤ P) (fun θ ht=>(orig.centralTurn x hx θ ht).1)
  have shiftMk (x t : ℝ) : (⟨x,t⟩:ℂ)+⟨0,P⟩=⟨x,t+P⟩ := by apply Complex.ext <;> simp
  have cj (x t : ℝ) : conjCLE (⟨x,t⟩:ℂ)=⟨x,-t⟩ := by apply Complex.ext <;> simp
  let g : CMOrderedConicalWindow T P Q (2*Q) := {
    width := b
    v := fun d=>cmOrientedHeight d h
    u := fun d=>cmAngularTranslate P (cmOrientedHeight d h)
    domain := fun d=>cmGeometricPairDomain d P U
    minimalPair := fun d=>one_actual_minimal_spatial_graph_generates_both_ordered_adjacent_logarithmic_minimal_graph_pairs_in_their_natural_open_domains orig.isOpen orig.minimal P (fun z hz hh=>(orig.separation z (subset_closure hz) (subset_closure hh)).1) d
    room := by
      intro d z hx ht
      have all := (hb z.re hx).2.2.1
      have basic : |z.im| < b z.re := by linarith
      have next : |z.im+P| < b z.re := (abs_add_le _ _).trans_lt (by rwa [abs_of_pos pp])
      have eqz : z=(⟨z.re,z.im⟩:ℂ) := rfl
      cases d
      · change conjCLE z∈U ∧ conjCLE (z+⟨0,P⟩)∈U
        nth_rewrite 1 [eqz];nth_rewrite 2 [eqz]
        rw [shiftMk,cj,cj]
        exact ⟨all _ (by rwa [abs_neg]),all _ (by rwa [abs_neg])⟩
      · exact ⟨all _ basic,by change z+⟨0,P⟩∈U;rw [eqz,shiftMk];exact all _ next⟩
    initial := by
      intro d
      have upper (θ:ℝ) (ht:|θ|≤P) : |h ⟨0,θ⟩| ≤ Q := by simpa using (orig.centralTurn 0 ⟨le_rfl,tp⟩ θ ht).2
      have z := upper 0 (by simpa using pp.le)
      have low := upper (-P) (by rw [abs_neg,abs_of_pos pp])
      have high := upper P (by rw [abs_of_pos pp])
      change cmOrientedHeight d h ⟨0,0⟩ - cmOrientedHeight d h ((⟨0,0⟩:ℂ)+⟨0,P⟩) ≤ _
      rw [shiftMk,zero_add]
      cases d
      · change -h (conjCLE ⟨0,0⟩)-(-h (conjCLE ⟨0,P⟩)) ≤ _
        rw [cj,cj,neg_zero]
        linarith only [(abs_le.mp z).1,(abs_le.mp low).2]
      · change h ⟨0,0⟩-h ⟨0,P⟩ ≤ _
        linarith only [(abs_le.mp z).2,(abs_le.mp high).1]
    radialPositive := fun d _ hx => by simpa only [cmAngularTranslate,cmTurnDifference,shiftMk] using (radial d hx).1
    radialDiff := fun d _ hx => by simpa only [cmAngularTranslate,cmTurnDifference,shiftMk] using (radial d hx).2.1
    radialRate := fun d _ hx => by simpa only [cmAngularTranslate,cmTurnDifference,shiftMk] using (radial d hx).2.2.1
    wall := by
      intro x hx
      obtain ⟨bp,_,_,cl,hit⟩ := hb x hx
      rcases hit with cap | sides
      · exact Or.inl cap.ge
      right
      have actual (z : ℂ) (sz : z∈frontier U) (re : z.re=x) := orig.frontier z sz (re ▸ hx)
      have side : ∃ d, 2*Q*Real.exp x ≤ |cmOrientedHeight d h ⟨x,b x⟩| := by
        rcases sides with hi|lo
        · exact ⟨true,actual _ hi rfl⟩
        · exact ⟨false,by change 2*Q*Real.exp x ≤ |-h (conjCLE ⟨x,b x⟩)|;rw [cj,abs_neg];exact actual _ lo rfl⟩
      obtain ⟨d,sd⟩ := side
      refine ⟨d,⟨bp.le,?_,sd,?_,?_,?_⟩,?_⟩
      · intro θ ht _
        have cap := (orig.centralTurn x ⟨hx.1.le,hx.2.le⟩ θ (by rw [abs_of_nonneg ht.1];exact ht.2)).2
        cases d
        · change |-h (conjCLE ⟨x,θ⟩)| ≤ _;rw [cj,abs_neg];exact (orig.centralTurn x ⟨hx.1.le,hx.2.le⟩ (-θ) (by rw [abs_neg,abs_of_nonneg ht.1];exact ht.2)).2
        · exact cap
      · intro θ ht; exact (estimates d ht.1 (by linarith only [ht.2] : θ+P ≤ b x) cl).1
      · intro θ ht; exact (estimates d ht.1 (by linarith only [ht.2] : θ+P ≤ b x) cl).2.2.2.1
      · intro θ ht; exact (estimates d ht.1 (by linarith only [ht.2] : θ+P ≤ b x) cl).2.2.2.2
      · intro θ _;change cmOrientedHeight d h ((⟨x,θ⟩:ℂ)+⟨0,P⟩)=_;congr 1;apply Complex.ext <;> simp }
  exact ⟨g,rfl,fun x hx=>(hb x hx).2.2.1⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.one_minimal_graph_with_only_true_conical_side_boundary_supplies_the_entire_harnack_window_including_both_first_walls
