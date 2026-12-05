import TwoAxisHelicoid.PaperTheSameExactSouthernSphereArcOfANonsimpleMaterialCMBandStartsAndReturnsAtArbitrarilyShallowHeightsWhileItsEntireTraceStaysOnOneSideOfThatShallowUpperCut
import TwoAxisHelicoid.PaperTheGenuineHalfTurnOfAnExhaustiveCalibratedCMColumnBandLivesInTheExactSameOriginalDiskExhaustsAllMaterialAndPreservesAllRequiredRadialSlopes
import TwoAxisHelicoid.PaperTheAmbientHalfTurnOfAnArbitraryEmbeddedMinimalMaterialDiskCarriesItsTrueUnitNormalAndEveryLowCMFiberToTheOppositeSignedVerticalCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
theorem for_either_choice_of_signed_vertical_height_each_non_simple_complete_column_has_one_continuous_material_arc_on_an_exact_sphere_with_shallow_ends_one_sided_trace_and_a_definite_deep_excursion
    {M:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][ChartedSpace ℂ M]
    (Y:M→Fin 3→ℝ)(emb:IsClosedEmbedding Y)(paths:∀p q:M,Joined p q)
    (reg:∀q,RegularImmersionChart Y (chartAt ℂ q))(min:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {V:Set M}(op:IsOpen V)(K:closedBall (0:ℂ) 1≃ₜclosure V)(boundary:∀z:closedBall (0:ℂ) 1,z.val∈ball (0:ℂ) 1 ↔ (K z).val∈V)
    {lo ρ H μ:ℝ}(lp:0<lo)(rp:0<ρ)(Hp:0<H)(HM:H≤otherHalfLemmaBHMax ρ/2)(μp:0≤μ)(μH:μ≤H/4)
    (inRad:otherHalfCs*lo≤ρ/4)(hR:otherHalfCs*lo≤H/4)
    (fence:∀q∈frontier V,4*ρ<dist (coordinateToEuclidean (Y q)) 0)
    {j:ℕ}(m1:1≤j)(ns:j≠1){u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}
    (sheets:OtherHalfOrderedSheets lo (2*ρ) 0 (10*Real.pi) u g)(two:OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u)
    (main:∀x∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u x|<μ ∧ ∃q∈V,Y q=otherHalfBandMap (x.1,x.2,u x))
    (mid:∀t:Fin j,∀x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),∃q∈V,Y q=otherHalfBandMap (x.1,x.2,g t x))
    (whole:∀q∈V,Y q∈otherHalfBandSpace lo (2*ρ) 0 (10*Real.pi) u → ∃t:Fin j,∃x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),Y q=otherHalfBandMap (x.1,x.2,g t x))
    (lip:∀φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi),∀r∈Icc lo (2*ρ),∀r'∈Icc lo (2*ρ),|u (r,φ)-u (r',φ)|≤(1/100:ℝ)*|r-r'|)
    (lipg:∀t:Fin j,∀φ∈Ioo (0:ℝ) (10*Real.pi),∀r∈Ioo lo (2*ρ),∀r'∈Ioo lo (2*ρ),|g t (r,φ)-g t (r',φ)|≤(1/100:ℝ)*|r-r'|)
    (n:M→E3)(nc:Continuous n)(units:∀q,TubeUnitNormalAt Y q (n q))
    (tr:∀q:M,∀r∈Icc lo (2*ρ),∀φ h:ℝ,|h|<μ → Y q=otherHalfBandMap (r,φ,h) → n q 2≠0):
    ∀d:ℝ,(d=1 ∨ d= -1)→∃R∈Ioo (7*ρ/4) (15*ρ/8),∃γ:ℝ→M,ContinuousOn γ (Icc (0:ℝ) 1) ∧
      |Y (γ 0) 2|<μ ∧ |Y (γ 1) 2|<μ ∧ (∀t∈Icc (0:ℝ) 1,γ t∈V ∧ ‖coordinateToEuclidean (Y (γ t))‖=R ∧ -μ≤d*Y (γ t) 2) ∧
      ∃t∈Icc (0:ℝ) 1,H/4<d*Y (γ t) 2:=by
  intro d sg
  rcases sg.symm with neg|pos
  · subst d
    obtain ⟨R,rb,γ,cont,begin_,end_,stay,t,bt,low⟩:=each_non_simple_calibrated_material_band_has_one_continuous_spherical_southern_excursion_with_both_endpoints_in_its_shallow_turn_gap_and_its_whole_trace_below_the_shallow_upper_cut Y emb paths reg min op K boundary lp rp Hp HM μp μH inRad hR fence m1 ns sheets two main mid whole lip lipg n nc units tr
    refine ⟨R,rb,γ,cont,begin_,end_,?_,t,bt,?_⟩
    · intro v bv
      obtain ⟨vV,radius,cap⟩:=stay v bv
      exact ⟨vV,radius,by linarith only [cap]⟩
    · linarith only [low]
  subst d
  let Z:=halfTurnX ∘ Y
  obtain ⟨embed,reg',min',n',nc',un',vert,mag,orig⟩:=the_ambient_half_turn_of_a_complete_original_colding_minicozzi_band_preserves_proper_minimality_and_transports_every_true_unit_normal_to_the_opposite_signed_pole Y emb reg min n nc units
  obtain ⟨S,inner⟩:=a_spatial_half_turn_reversing_both_the_vertical_and_the_true_polar_angle_preserves_the_complete_ordered_colding_minicozzi_band_and_its_centered_inner_two_valued_graph sheets two
  obtain ⟨a,b,c,d,f⟩:=reflection_of_vertical_height_and_polar_angle_preserves_same_disk_realization_ambient_exhaustion_and_all_uniform_radial_lipschitz_bounds_of_an_actual_colding_minicozzi_band Y V main mid whole lip lipg
  have edge(q:M)(qh:q∈frontier V):4*ρ<dist (coordinateToEuclidean (Z q)) 0:=by
    rw [dist_zero_right,mag,←dist_zero_right];exact fence q qh
  have tilt(q:M)(r:ℝ)(hr:r∈Icc lo (2*ρ))(φ h:ℝ)(hs:|h|<μ)(value:Z q=otherHalfBandMap (r,φ,h)):n' q 2≠0:=by
    rw [vert]
    exact neg_ne_zero.mpr (tr q r hr (-φ) (-h) (by rwa [abs_neg]) (orig q r φ h value))
  obtain ⟨R,rb,γ,cont,begin_,end_,stay,t,bt,low⟩:=each_non_simple_calibrated_material_band_has_one_continuous_spherical_southern_excursion_with_both_endpoints_in_its_shallow_turn_gap_and_its_whole_trace_below_the_shallow_upper_cut Z embed paths reg' min' op K boundary lp rp Hp HM μp μH inRad hR edge m1 ns S inner a b c d f n' nc' un' tilt
  change |-Y (γ 0) 2|<μ at begin_
  change |-Y (γ 1) 2|<μ at end_
  change -Y (γ t) 2< -H/4 at low
  refine ⟨R,rb,γ,cont,by simpa only [abs_neg] using begin_,by simpa only [abs_neg] using end_,?_,t,bt,by linarith only [low]⟩
  intro v bv
  obtain ⟨vV,rad,upper⟩:=stay v bv
  rw [mag] at rad
  change -Y (γ v) 2≤μ at upper
  exact ⟨vV,rad,by linarith only [upper]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_either_choice_of_signed_vertical_height_each_non_simple_complete_column_has_one_continuous_material_arc_on_an_exact_sphere_with_shallow_ends_one_sided_trace_and_a_definite_deep_excursion
