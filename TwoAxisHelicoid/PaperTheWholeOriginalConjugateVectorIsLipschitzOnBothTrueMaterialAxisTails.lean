import TwoAxisHelicoid.PaperEveryActualShortPhysicalPathControlsItsTrueEndConjugate
import TwoAxisHelicoid.PaperCompleteOriginalAxesHaveExactChordPathsAndTheOtherAxisStaysFar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The full vector companion, in all three coordinates simultaneously, has
physical Lipschitz constant one on either straight original axis tail and
grows at most linearly on the union of the two tails. -/
theorem entire_material_axis_conjugate_is_lipschitz_at_both_ends_and_has_linear_vector_growth
    (s:PaperSurface){K:Set s.carrier}(ck:IsCompact K)(Y:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖≤‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3)(unit:‖m‖=1)(line:∀t:ℝ,t • m∈s.image):
    ∃γ:ℝ→s.carrier,Continuous γ ∧ (∀t,coordinateToEuclidean (s.position (γ t))=t • m) ∧
      ∃B>0,∃C>0,
        (∀t u:ℝ,(B≤t ∧ B≤u) ∨ (t≤ -B ∧ u≤ -B) →
          dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y (γ u)))≤|t-u|) ∧
        (∀t:ℝ,B≤|t| → ‖coordinateToEuclidean (Y (γ t))‖≤C+|t|):=by
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=coordinateToEuclidean ∘ Y
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  choose γ eq using line
  have pos(t:ℝ):X (γ t)=t • m:=eq t
  have cont:Continuous γ:=emb.isInducing.continuous_iff.mpr (by rw [show X ∘ γ=(fun t:ℝ=>t • m) from funext pos];fun_prop)
  obtain ⟨b,inc⟩:=(ck.image emb.continuous).isBounded.subset_closedBall (0:E3)
  let B:=max 0 b+1
  have bp:0<B:=by dsimp [B];linarith only [le_max_left (0:ℝ) b]
  have room:b<B:=by dsimp [B];linarith only [le_max_right (0:ℝ) b]
  have d(t u:ℝ):dist (X (γ t)) (X (γ u))=|t-u|:=by
    rw [pos,pos,dist_eq_norm,←sub_smul,norm_smul,unit,mul_one,Real.norm_eq_abs]
  have toward(t u:ℝ)(far:B≤|t|-|t-u|):dist (Z (γ t)) (Z (γ u))≤|t-u|:=by
    have h:=material_segment_on_a_true_axis_has_its_exact_ambient_chord_length X emb.isEmbedding m unit
      (fun z=>⟨γ z,pos z⟩) (γ t) (γ u) (pos t) (pos u)
    rw [d] at h
    have path:HasShortPhysicalPath (fun r=> (1:ℝ) • coordinateToEuclidean (s.position r)) (γ t) (γ u) |t-u|:=by
      simpa only [X,Function.comp_def,one_smul] using h
    have bound:=actual_short_physical_path_controls_original_end_companion s K Y law 1 path (by
      intro p near kp
      simp only [one_smul] at near
      have core:‖X p‖≤b:=mem_closedBall_zero_iff.mp (inc (mem_image_of_mem X kp))
      have tri:=dist_triangle (X (γ t)) (X p) 0
      rw [dist_zero_right,dist_zero_right,dist_comm (X (γ t)) (X p),pos,norm_smul,unit,mul_one,Real.norm_eq_abs] at tri
      change dist (X p) (X (γ t))≤|t-u| at near
      rw [pos] at near
      linarith only [tri,near,far,core,room])
    simpa only [Z,Function.comp_def,one_smul,dist_comm (coordinateToEuclidean (Y (γ u))) (coordinateToEuclidean (Y (γ t)))] using bound
  have both(t u:ℝ)(sides:(B≤t ∧ B≤u) ∨ (t≤ -B ∧ u≤ -B)):dist (Z (γ t)) (Z (γ u))≤|t-u|:=by
    by_cases order:|u|≤|t|
    · apply toward
      rcases sides with ⟨h,k⟩|⟨h,k⟩
      · rw [abs_of_pos (bp.trans_le k),abs_of_pos (bp.trans_le h)] at order
        rw [abs_of_pos (bp.trans_le h),abs_of_nonneg (sub_nonneg.mpr order)];linarith
      · have hn:t<0:=by linarith
        have kn:u<0:=by linarith
        rw [abs_of_neg kn,abs_of_neg hn] at order;rw [abs_of_neg hn,abs_of_nonpos (by linarith:t-u≤0)];linarith
    · rw [dist_comm,abs_sub_comm]
      apply toward
      rcases sides with ⟨h,k⟩|⟨h,k⟩
      · rw [abs_of_pos (bp.trans_le k),abs_of_pos (bp.trans_le h)] at order
        rw [abs_of_pos (bp.trans_le k),abs_of_nonneg (by linarith:u-t≥0)];linarith
      · have hn:t<0:=by linarith
        have kn:u<0:=by linarith
        rw [abs_of_neg kn,abs_of_neg hn] at order;rw [abs_of_neg kn,abs_of_nonpos (by linarith:u-t≤0)];linarith
  let C:=max ‖Z (γ B)‖ ‖Z (γ (-B))‖+1
  have cp:0<C:=by dsimp [C];linarith only [norm_nonneg (Z (γ B)),le_max_left ‖Z (γ B)‖ ‖Z (γ (-B))‖]
  refine ⟨γ,cont,pos,B,bp,C,cp,both,?_⟩
  intro t far
  by_cases side:0≤t
  · rw [abs_of_nonneg side] at far ⊢
    have dd:=both t B (Or.inl ⟨far,le_rfl⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr far)] at dd
    have tri:=dist_triangle (Z (γ t)) (Z (γ B)) 0
    rw [dist_zero_right,dist_zero_right] at tri
    change ‖Z (γ t)‖≤C+t
    dsimp only [C];linarith only [tri,dd,bp,le_max_left ‖Z (γ B)‖ ‖Z (γ (-B))‖]
  · have nt:t<0:=lt_of_not_ge side
    rw [abs_of_neg nt] at far ⊢
    have dd:=both t (-B) (Or.inr ⟨by linarith,le_rfl⟩)
    rw [abs_of_nonpos (by linarith:t- -B≤0)] at dd
    have tri:=dist_triangle (Z (γ t)) (Z (γ (-B))) 0
    rw [dist_zero_right,dist_zero_right] at tri
    change ‖Z (γ t)‖≤C+ -t
    dsimp only [C];linarith only [tri,dd,bp,le_max_right ‖Z (γ B)‖ ‖Z (γ (-B))‖]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.entire_material_axis_conjugate_is_lipschitz_at_both_ends_and_has_linear_vector_growth

