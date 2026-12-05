import TwoAxisHelicoid.PaperEveryActualControlledOriginalCurvatureCoreHasTwoStrictlyOppositelyOrientedMacroscopicInterleavingSheetsAndShortPathsToBoth
import TwoAxisHelicoid.PaperDivergingOriginalCurvatureMarksCanBeMovedByVanishingTrueMaterialLengthToCoresWithDivergingSelfNormalizedIntrinsicControlOnExactlyTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The required intrinsic control length is determined before the
sequence of cores, and depends only on the turn count and slope. -/
theorem one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core {m:ℕ}(count:24≤ m){η:ℝ}(ep:0<η):
    ∃K>0,∀(s:PaperSurface){l:Filter ℕ}{a:ℕ→ℝ} ,(∀i,0<a i)→Tendsto a l (𝓝 0)→∀(q:ℕ→s.carrier){z:E3},z≠0→∀{N:E3→E3},IsGeometricUnitNormalField s.image N→
    let X:=fun i (w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    let c:=fun i=>κ i (q i)
    Tendsto (fun i=>X i (q i)) l (𝓝 z)→Tendsto c l atTop→
    (∀ᶠ i in l,∀w:s.carrier,HasShortPhysicalPath (X i) (q i) w (K/c i)→κ i w≤2*c i)→
    ∃σ L C:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧
      ∀ᶠ i in l,Nonempty (OppositelyOrientedOriginalInterleavingSheets s N (a i) (q i) (C/c i) L m σ) := by
  obtain ⟨σ₀,s₀,pairs⟩:=every_controlled_intrinsic_blowup_core_has_two_genuine_macroscopic_sheets_with_globally_opposite_geometric_orientation
  let E:=2*Real.pi*(m:ℝ)+1
  have Ep:0<E:=by dsimp only [E];positivity
  let σ:=min (min σ₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))
  have sp:0<σ:=lt_min (lt_min s₀ ep) (lt_min (by norm_num) (div_pos (by norm_num) Ep))
  have smin:σ≤σ₀:=(min_le_left _ _).trans (min_le_left _ _)
  have sη:σ≤η:=(min_le_left _ _).trans (min_le_right _ _)
  have slim:σ≤1/1000:=(min_le_right _ _).trans (min_le_left _ _)
  have total:= (le_div_iff₀ Ep).mp ((min_le_right (min σ₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))).trans (min_le_right _ _))
  have prod:2*Real.pi*(m:ℝ)*σ≤1/100:=by change σ*E≤1/100 at total;dsimp only [E] at total;nlinarith only [total,sp]
  obtain ⟨C,D,C₃,U,J,c1,d8,_,up,_,all⟩:=pairs count sp slim smin prod
  refine ⟨U+1,by positivity,?_⟩
  intro s l a ap shr q z nz N normal X κ c location grow control
  obtain ⟨B,_,make⟩:=all s
  let R:=‖z‖/32
  have zp:=norm_pos_iff.mpr nz
  have rp:0<R:=div_pos zp (by norm_num)
  have free:Tendsto (fun i=>a i*B+5*R+J/c i) l (𝓝 (5*R)):=by
    simpa only [zero_mul,zero_add,add_zero] using ((shr.mul_const B).add_const (5*R)).add (tendsto_const_nhds.div_atTop grow)
  have fit:Tendsto (fun i=>8*D*100*(C/c i)) l (𝓝 0):=by simpa only [mul_zero] using (tendsto_const_nhds.div_atTop grow : Tendsto (fun i=>C/c i) l (𝓝 0)).const_mul (8*D*100)
  refine ⟨σ,R/(2*D),C,sp,sη,div_pos rp (by linarith),c1,?_⟩
  filter_upwards [free.eventually_lt location.norm (show 5*R<‖z‖ by dsimp only [R];linarith),fit.eventually_lt_const rp,(tendsto_const_nhds.div_atTop grow : Tendsto (fun i=>U/c i) l (𝓝 0)).eventually_lt_const rp,grow.eventually_gt_atTop 0,control] with i far scale room cp cap
  have h:=make N normal (a i) (ap i) R rp (q i)
  exact ⟨(h far.le cp scale room cap).choose⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core
