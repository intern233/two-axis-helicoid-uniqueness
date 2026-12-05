import TwoAxisHelicoid.PaperEveryActualHighCurvatureSampleNearAFlatColumnCenterSelectsATrueExtrinsicBlowupPairInsideTheSamePrescribedPhysicalWindowWithArbitrarilyLargeOwnRadius
import TwoAxisHelicoid.PaperIfAllOrdinaryBlowdownsOfAnUnmarkedOriginalSurfaceAreGenuineParallelFoliationsThenAtEveryLargePhysicalScaleOneUniformlyLipschitzCurveTracksAllHotOriginalHeightsAndAllOtherSheetsFlatten
import TwoAxisHelicoid.PaperEveryGenuineBlowdownOfEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusFoliatesAllOfSpaceByParallelPlanesWithOneProperSingularColumn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter
open scoped Topology RealInnerProductSpace
/-- One frame and one Lipschitz column work simultaneously
for every positive and negative height in each designated compact family away
from zero. Each selected original curvature center has both a closed extrinsic
double-curvature ball and its own macroscopic CM spiral, actual cut and gap. -/
theorem every_sufficiently_large_original_scale_has_real_extrinsically_controlled_blowup_pairs_and_macroscopic_cm_spirals_on_both_arms_of_one_column_at_all_designated_heights
    {N:ℕ}(turns:24≤N){η:ℝ}(eta:0<η):
    ∃σ C₁ C₂ C₃:ℝ,0<σ ∧ σ≤η ∧ 1≤C₁ ∧ 8≤C₂ ∧ 0<C₃ ∧
    ∀s:PaperSurface,∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∀{u:ℝ→E3},SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (ν ∘ coordinateToEuclidean ∘ s.position) u →
    ∃C:ℝ,1≤C ∧ ∀R H:ℝ,∀τ>0,∀ρ>0,∀A>0,∀ε>0,∃d>0,∀a∈Ioo (0:ℝ) d,
      let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
      let κ:=surfaceCurvatureScale (fun p=>a • s.position p)
      ∃(m:E3)(β:ℝ→E3),‖m‖=1 ∧ ‖m-u a‖<ε ∧ β 0=0 ∧ (∀t,inner ℝ (β t) m=t) ∧
        (∀t v:ℝ,dist (β t) (β v)≤C*|t-v|) ∧ Continuous β ∧
        (∀t:ℝ,τ≤|t| → |t|≤R → ∃q:s.carrier,dist (X q) (β t)<ρ ∧ H<κ q ∧ 0<κ q ∧
          (∀w:s.carrier,dist (X w) (X q)≤A/κ q → dist (X w) (β t)<ρ ∧ κ w≤2*κ q) ∧
          Nonempty (OriginalCapturedSpiralGapWitness s a q (C₁/κ q) (τ/32) N σ C₁ C₂ C₃)) ∧
        ∀p:s.carrier,‖X p‖≤R → ρ≤dist (X p) (β (inner ℝ (X p) m)) →
          surfaceCurvatureScale s.position p<ε*a ∧ (‖ν (coordinateToEuclidean (s.position p))-m‖<ε ∨ ‖ν (coordinateToEuclidean (s.position p))+m‖<ε):=by
  obtain ⟨ε₀,e₀,graph⟩:=every_intrinsically_controlled_high_curvature_core_exhibits_the_actual_large_centered_cut_and_all_cm_data_for_one_genuine_macroscopic_spiral_gap
  let E:=2*Real.pi*(N:ℝ)+1
  have epos:0<E:=by dsimp [E];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N : (0:ℝ)≤N)]
  let σ:=min (min ε₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))
  have sp:0<σ:=lt_min (lt_min e₀ eta) (lt_min (by norm_num) (div_pos (by norm_num) epos))
  have et:σ≤η:=(min_le_left _ _).trans (min_le_right _ _)
  have se:σ≤ε₀:=(min_le_left _ _).trans (min_le_left _ _)
  have ss:σ≤1/1000:=(min_le_right _ _).trans (min_le_left _ _)
  have width:2*Real.pi*(N:ℝ)*σ≤1/100:=by
    have b:σ*E≤1/100:=(le_div_iff₀ epos).mp ((min_le_right (min ε₀ η) _).trans (min_le_right _ _))
    dsimp [E] at b;nlinarith only [b,sp]
  obtain ⟨C₁,C₂,C₃,c1,c2,c3,geom⟩:=graph turns sp ss se width
  refine ⟨σ,C₁,C₂,C₃,sp,et,c1,c2,c3,?_⟩
  intro s ν normal u samp
  obtain ⟨B,bp,build⟩:=geom s
  obtain ⟨C,c,spine⟩:=if_all_raw_limits_are_genuine_parallel_foliations_then_at_every_sufficiently_far_physical_scale_one_uniformly_lipschitz_spine_tracks_all_bounded_hot_heights_and_all_original_material_outside_its_tube_is_flat s normal samp (fun {a} D {m} f=>D.every_real_height_of_every_genuine_blowdown_of_every_unmarked_original_surface_carries_an_entire_flat_plane f)
  refine ⟨C,c,?_⟩
  intro R H τ tp ρ rp A ap ε ep
  let r:=τ/32
  have rpos:0<r:=div_pos tp (by norm_num)
  let b:=min ρ (τ/4)
  have pos:0<b:=lt_min rp (by positivity)
  let J:=max A (9*C₁)
  have jp:0<J:=ap.trans_le (le_max_left _ _)
  let K₀:=max H (8*C₂*100*C₁/r)
  obtain ⟨K,_,pick⟩:=a_sufficiently_hot_original_sample_selects_a_true_extrinsically_doubled_pair_of_any_desired_own_radius_inside_the_same_fixed_window s pos jp K₀
  obtain ⟨d,dp,large⟩:=spine R K (b/4) (by positivity) ε ep
  refine ⟨min d (τ/(4*B)),lt_min dp (div_pos tp (by positivity)),?_⟩
  intro a ha X κ
  obtain ⟨m,β,unit,ang,zero,lev,lip,ct,atHeight,off⟩:=large a ⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩
  refine ⟨m,β,unit,ang,zero,lev,lip,ct,?_,?_⟩
  · intro t rangeLower rangeUpper
    obtain ⟨p,hot,hit⟩:=atHeight t (abs_le.mp rangeUpper)
    have kp:K<κ p:=by
      have h:=positive_surface_dilation_curvature s.regular_charts s.minimal ha.1 0 p
      simp only [sub_zero] at h
      change K<surfaceCurvatureScale (fun q=>a • s.position q) p
      rw [h]
      exact (lt_div_iff₀ ha.1).mpr hot
    obtain ⟨q,near,_,high,qpos,cap⟩:=pick a ha.1 (β t) p hit kp
    change K₀<κ q at high
    change 0<κ q at qpos
    have core:‖β t‖≥τ:=by
      have val:=abs_real_inner_le_norm (β t) m
      rw [lev,unit,mul_one] at val
      exact rangeLower.trans val
    have distQ:dist (X q) (β t)<b:=near
    have bound:‖β t‖≤‖X q‖+dist (X q) (β t):=by
      simpa only [dist_zero_right,dist_comm (β t) (X q),add_comm] using dist_triangle (β t) (X q) 0
    have dsmall:0<a ∧ a<τ/(4*B):=⟨ha.1,ha.2.trans_le (min_le_right _ _)⟩
    have far:a*B+5*r≤‖X q‖:=by
      have boundA:=(lt_div_iff₀ (by positivity:0<4*B)).mp dsmall.2
      dsimp [r];nlinarith only [boundA,core,bound,distQ,min_le_right ρ (τ/4),tp]
    have fits:8*C₂*100*(C₁/κ q)<r:=by
      have h:(8*C₂*100*C₁)/r<κ q:=(le_max_right _ _).trans_lt high
      rw [div_lt_iff₀ rpos] at h
      rw [←mul_div_assoc,div_lt_iff₀ qpos]
      linarith only [h]
    have control(w:s.carrier)(path:HasShortPhysicalPath X q w (9*(C₁/κ q))):κ w≤2*κ q:=by
      apply (cap w ?_).2
      have bd:=path.dist_le
      exact bd.trans (by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (le_max_right A _) qpos.le)
    refine ⟨q,near.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt high,qpos,?_,build a ha.1 r rpos q far qpos fits control⟩
    intro w dqw
    obtain ⟨close,cmp⟩:=cap w (dqw.trans (div_le_div_of_nonneg_right (le_max_left A _) qpos.le))
    exact ⟨close.trans_le (min_le_left _ _),cmp⟩
  · intro p pr away
    exact off p pr (((show b/4≤b by linarith only [pos]).trans (min_le_left _ _)).trans away)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_large_original_scale_has_real_extrinsically_controlled_blowup_pairs_and_macroscopic_cm_spirals_on_both_arms_of_one_column_at_all_designated_heights
