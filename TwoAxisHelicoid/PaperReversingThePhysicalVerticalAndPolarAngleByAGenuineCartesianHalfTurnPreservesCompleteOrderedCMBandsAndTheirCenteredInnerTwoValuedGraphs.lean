import TwoAxisHelicoid.PaperAnArbitrarilyThinTrueColumnCMBandAutomaticallyCarriesTheRequiredColdingMinicozziInnerTwoValuedGraphWithItsActualConeAndOscillationBounds
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
def halfTurnColumnPrimary (u:ℝ×ℝ→ℝ)(x:ℝ×ℝ):ℝ:= -u (x.1,12*Real.pi-x.2)
def halfTurnColumnIntermediate {j:ℕ}(g:Fin j→ℝ×ℝ→ℝ)(i:Fin j)(x:ℝ×ℝ):ℝ:= -g i.rev (x.1,10*Real.pi-x.2)
theorem the_horizontal_cartesian_half_turn_of_a_colding_minicozzi_band_map_reverses_its_height_and_reflects_its_angle_in_any_integral_full_turn
    (N:ℕ)(r φ h:ℝ):halfTurnX (otherHalfBandMap (r,φ,h))=otherHalfBandMap (r,(N:ℝ)*(2*Real.pi)-φ,-h):=by
  ext i;fin_cases i <;> simp [halfTurnX,otherHalfBandMap,Real.cos_nat_mul_two_pi_sub,Real.sin_nat_mul_two_pi_sub]
theorem a_spatial_half_turn_reversing_both_the_vertical_and_the_true_polar_angle_preserves_the_complete_ordered_colding_minicozzi_band_and_its_centered_inner_two_valued_graph
    {lo hi:ℝ}{j:ℕ}{u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}(S:OtherHalfOrderedSheets lo hi 0 (10*Real.pi) u g)
    (two:OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u):
    OtherHalfOrderedSheets lo hi 0 (10*Real.pi) (halfTurnColumnPrimary u) (halfTurnColumnIntermediate g) ∧
    OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) (halfTurnColumnPrimary u):=by
  let θ:=(0+10*Real.pi)/2-Real.pi
  let D:=Icc lo hi ×ˢ Icc (0:ℝ) (10*Real.pi+2*Real.pi)
  let K:=otherHalfBandStrip lo hi 0 (10*Real.pi)
  let U:=fun x:ℝ×ℝ=>(x.1,12*Real.pi-x.2)
  let G:=fun x:ℝ×ℝ=>(x.1,10*Real.pi-x.2)
  have cu:Continuous U:=by dsimp [U];fun_prop
  have cg:Continuous G:=by dsimp [G];fun_prop
  have ud(x:ℝ×ℝ)(hx:x∈D):U x∈D:=⟨hx.1,by change 0≤12*Real.pi-x.2;linarith only [hx.2.2],by change 12*Real.pi-x.2≤_;linarith only [hx.2.1]⟩
  have gd(x:ℝ×ℝ)(hx:x∈K):G x∈K:=⟨hx.1,by change 0<10*Real.pi-x.2;linarith only [hx.2.2],by change 10*Real.pi-x.2<_;linarith only [hx.2.1]⟩
  have shift(t:ℝ):12*Real.pi-(t+2*Real.pi)=10*Real.pi-t:=by ring
  have turn(t:ℝ):10*Real.pi-t+2*Real.pi=12*Real.pi-t:=by ring
  have twice:12*Real.pi=2*θ+4*Real.pi:=by dsimp only [θ];ring
  have ud'(x:ℝ×ℝ)(hx:x∈Icc lo (3*lo) ×ˢ Icc θ (θ+4*Real.pi)):U x∈Icc lo (3*lo) ×ˢ Icc θ (θ+4*Real.pi):=⟨hx.1,by change θ≤12*Real.pi-x.2;linarith only [hx.2.2,twice],by change 12*Real.pi-x.2≤θ+4*Real.pi;linarith only [hx.2.1,twice]⟩
  constructor
  · constructor
    · refine ⟨S.band.r_in_pos,S.band.radii,S.band.angles,(S.band.continuousU.comp cu.continuousOn ud).neg,?_⟩
      intro r rr φ hp
      have sep:=S.band.strictSep r rr (10*Real.pi-φ) ⟨by linarith only [hp.2],by linarith only [hp.1]⟩
      rw [turn] at sep
      change -u (r,12*Real.pi-(φ+2*Real.pi))< -u (r,12*Real.pi-φ)
      rw [shift];exact neg_lt_neg sep
    · intro i;exact ((S.continuousG i.rev).comp cg.continuousOn gd).neg
    · intro i x hx
      have h:=S.between i.rev (G x) (gd _ hx)
      change u (x.1,10*Real.pi-x.2+2*Real.pi)<g i.rev (G x) ∧ g i.rev (G x)<u (G x) at h
      rw [turn] at h
      change -u (x.1,12*Real.pi-(x.2+2*Real.pi))< -g i.rev (G x) ∧ -g i.rev (G x)< -u (x.1,12*Real.pi-x.2)
      rw [shift]
      exact ⟨neg_lt_neg h.2,neg_lt_neg h.1⟩
    · intro i k ik x hx
      exact neg_lt_neg (S.ordered k.rev i.rev (Fin.rev_lt_rev.mpr ik) (G x) (gd _ hx))
  · refine ⟨two.r₀_pos,(two.continuousU.comp cu.continuousOn ud').neg,?_,?_,?_⟩
    · intro r hr φ hp
      have bound:10*Real.pi-φ∈Icc θ (θ+2*Real.pi):=⟨by linarith only [hp.2,twice],by linarith only [hp.1,twice]⟩
      have se:=two.strictSep r hr (10*Real.pi-φ) bound
      rw [turn] at se
      change -u (r,12*Real.pi-(φ+2*Real.pi))< -u (r,12*Real.pi-φ)
      rw [shift];exact neg_lt_neg se
    · intro r hr φ hp
      change |-u (r,12*Real.pi-φ)|≤r
      rw [abs_neg]
      exact two.coneBound r hr _ (ud' (r,φ) ⟨hr,hp⟩).2
    · intro r hr φ hp w hw ξ hx
      have nn:=two.oscBound r hr _ (ud' (r,φ) ⟨hr,hp⟩).2 w hw _ (ud' (w,ξ) ⟨hw,hx⟩).2
      simpa only [halfTurnColumnPrimary,neg_sub_neg,abs_sub_comm (u (w,12*Real.pi-ξ)) (u (r,12*Real.pi-φ))] using nn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_spatial_half_turn_reversing_both_the_vertical_and_the_true_polar_angle_preserves_the_complete_ordered_colding_minicozzi_band_and_its_centered_inner_two_valued_graph
#print axioms TwoAxisHelicoid.Paper.the_horizontal_cartesian_half_turn_of_a_colding_minicozzi_band_map_reverses_its_height_and_reflects_its_angle_in_any_integral_full_turn
