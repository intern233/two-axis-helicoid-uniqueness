import TwoAxisHelicoid.PaperEveryNonsimpleCompleteMaterialCMBandHasAGenuineDeepSouthernArcOnOneExactSphereFromItsSpecifiedMainTurnToOneInterleavingSheetAtTheSpecifiedExitAzimuth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
theorem each_non_simple_calibrated_material_band_has_one_continuous_spherical_southern_excursion_with_both_endpoints_in_its_shallow_turn_gap_and_its_whole_trace_below_the_shallow_upper_cut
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
    ∃R∈Ioo (7*ρ/4) (15*ρ/8),∃γ:ℝ→M,ContinuousOn γ (Icc (0:ℝ) 1) ∧ |Y (γ 0) 2|<μ ∧ |Y (γ 1) 2|<μ ∧
      (∀t∈Icc (0:ℝ) 1,γ t∈V ∧ ‖coordinateToEuclidean (Y (γ t))‖=R ∧ Y (γ t) 2≤μ) ∧
      ∃t∈Icc (0:ℝ) 1,Y (γ t) 2< -H/4:=by
  obtain ⟨R,rb,r₀,rb₀,r₁,rb₁,l,γ,cont,first,last,all,deep⟩:=each_non_simple_calibrated_original_column_band_has_one_exact_spherical_material_arc_from_its_prescribed_main_turn_to_one_interleaving_sheet_at_its_exit_ray_and_reaches_definite_southern_height_on_that_same_arc Y emb paths reg min op K boundary lp rp Hp HM μp μH inRad hR fence m1 ns sheets two main mid whole lip lipg n nc units tr
  let φ₀:=10*Real.pi+15*Real.pi/8
  let φ₁:=10*Real.pi-Real.pi/4
  have small:lo< R/2:=by nlinarith only [inRad,mul_lt_mul_of_pos_right otherHalfCs_gt_two lp,rb.1,rp]
  have lo₀:lo≤r₀:=(small.trans rb₀.1).le
  have lo₁:lo<r₁:=small.trans rb₁.1
  have d₀:(r₀,φ₀)∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi):=⟨⟨lo₀,rb₀.2.le⟩,by dsimp only [φ₀];constructor <;> linarith only [Real.pi_pos]⟩
  have d₁:(r₁,φ₁)∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi):=⟨⟨lo₁,rb₁.2⟩,by dsimp only [φ₁];constructor <;> linarith only [Real.pi_pos]⟩
  have bound₁:=abs_lt.mp (main (r₁,φ₁) ⟨⟨lo₁.le,rb₁.2.le⟩,by dsimp only [φ₁];constructor <;> linarith only [Real.pi_pos]⟩).1
  have bound₂:=abs_lt.mp (main (r₁,φ₁+2*Real.pi) ⟨⟨lo₁.le,rb₁.2.le⟩,by dsimp only [φ₁];constructor <;> linarith only [Real.pi_pos]⟩).1
  have gap:=sheets.between l (r₁,φ₁) d₁
  refine ⟨R,rb,γ,cont,?_,?_,all,deep⟩
  · rw [first];exact (main (r₀,φ₀) d₀).1
  · rw [last];change |g l (r₁,φ₁)|<μ
    exact abs_lt.mpr ⟨bound₂.1.trans gap.1,gap.2.trans bound₁.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_non_simple_calibrated_material_band_has_one_continuous_spherical_southern_excursion_with_both_endpoints_in_its_shallow_turn_gap_and_its_whole_trace_below_the_shallow_upper_cut
