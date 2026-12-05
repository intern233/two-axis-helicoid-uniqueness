import TwoAxisHelicoid.PaperAnIntrinsicallyEscapingSheetInABoundedSpatialCurvatureWindowForcesArbitrarilyHighCurvatureInTheSameFixedSpatialBallAtExplicitlyFiniteTruePathDistanceBeforeTheGenus
import TwoAxisHelicoid.PaperAnIntrinsicallyEscapingSheetAtBoundedSpatialDistanceFromACurvatureCoreForcesASecondarySingularityInsideAnyClosedRegionWhoseComplementHasUniformCurvatureInAllTrueFinitePathWindows
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Compactness selects the same spatial concentration for every later
choice of a slowly shrinking true physical path budget. Each original
sample still has a genuine path from the prescribed material mark. -/
theorem in_one_compact_spatial_window_curvature_witnesses_at_each_threshold_with_finite_intrinsic_budgets_select_one_fixed_singularity_reachable_with_every_prescribed_diverging_normalized_path_budget
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(a c:ℕ→ℝ)(p:ℕ→s.carrier)(o:ℕ→E3)
    {K:Set E3}(compact:IsCompact K)(grow:Tendsto c (l:Filter ℕ) atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    (∀k:ℕ,∃M>0,∀ᶠ i in (l:Filter ℕ),∃u:s.carrier,Z i u∈K ∧ HasShortPhysicalPath (X i) (p i) u (M/c i) ∧ (k:ℝ)<(c i)⁻¹*κ i u)→
    ∃x∈K,x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ) ∧
      (∀r>0,∀H:ℝ,∃M>0,∀ᶠ i in (l:Filter ℕ),∃u:s.carrier,dist (Z i u) x<r ∧ (H<(c i)⁻¹*κ i u ∧ HasShortPhysicalPath (X i) (p i) u (M/c i))) ∧
      ∀v:ℕ→ℝ,Tendsto (fun i=>v i*c i) (l:Filter ℕ) atTop→
      ∃q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (q i)) (l:Filter ℕ) atTop ∧
        ∀ᶠ i in (l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (q i) (v i) := by
  classical
  intro X κ Z all
  choose M mp witness using all
  let F:=fun k i (u:s.carrier)=>Z i u∈K ∧ HasShortPhysicalPath (X i) (p i) u (M k/c i) ∧ (k:ℝ)<(c i)⁻¹*κ i u
  let u:=fun k i=>if good:∃v,F k i v then good.choose else p i
  have data(k:ℕ):∀ᶠ i in (l:Filter ℕ),F k i (u k i):=(witness k).mono (fun i yes=>by dsimp only [u];rw [dite_eq_left yes];exact yes.choose_spec)
  have spatial(k:ℕ):∃y∈K,Tendsto (fun i=>Z i (u k i)) (l:Filter ℕ) (𝓝 y):=compact.ultrafilter_le_nhds' (l.map (fun i=>Z i (u k i))) ((data k).mono (fun _ f=>f.1))
  choose y yk loc using spatial
  obtain ⟨x,xk,yx⟩:=compact.ultrafilter_le_nhds' (l.map y) (show ∀ᶠ k in (l:Filter ℕ),y k∈K from Eventually.of_forall yk)
  have center:Tendsto y (l:Filter ℕ) (𝓝 x):=yx
  have budget(r:ℝ)(rp:0<r)(H:ℝ):∃M>0,∀ᶠ i in (l:Filter ℕ),∃v:s.carrier,dist (Z i v) x<r ∧ H<(c i)⁻¹*κ i v ∧ HasShortPhysicalPath (X i) (p i) v (M/c i):=by
    have nGrow:Tendsto (fun k:ℕ=>(k:ℝ)) (l:Filter ℕ) atTop:=tendsto_natCast_atTop_atTop.mono_left finer
    obtain ⟨k,close,large⟩:=((center.eventually (ball_mem_nhds x (half_pos rp))).and (nGrow.eventually_gt_atTop H)).exists
    refine ⟨M k,mp k,?_⟩
    filter_upwards [data k,(loc k).eventually (ball_mem_nhds (y k) (half_pos rp))] with i val inBall
    refine ⟨u k i,(dist_triangle _ (y k) x).trans_lt ?_,large.trans val.2.2,val.2.1⟩
    change dist (y k) x<r/2 at close
    change dist (Z i (u k i)) (y k)<r/2 at inBall
    linarith only [close,inBall]
  refine ⟨x,xk,?_,budget,?_⟩
  · intro r rp H
    obtain ⟨_,_,ev⟩:=budget r rp H
    filter_upwards [ev] with i ⟨v,dist,high,_⟩
    exact ⟨v,by simpa only [inv_inv] using dist,high⟩
  · intro v slow
    let e:=fun k:ℕ=>1/((k:ℝ)+1)
    have ep(k:ℕ):0<e k:=by dsimp only [e];positivity
    let G:=fun k i (q:s.carrier)=>dist (Z i q) x<e k ∧ (k:ℝ)<(c i)⁻¹*κ i q ∧ HasShortPhysicalPath (X i) (p i) q (v i)
    have ev(k:ℕ):∀ᶠ i in (l:Filter ℕ),∃q,G k i q:=by
      obtain ⟨B,_,base⟩:=budget (e k) (ep k) k
      filter_upwards [base,slow.eventually_ge_atTop B,grow.eventually_gt_atTop 0] with i ⟨q,dist,hot,path⟩ allow ci
      exact ⟨q,dist,hot,path.mono ((div_le_iff₀ ci).mpr allow)⟩
    let k:=fun i=>Nat.findGreatest (fun j=>∃q,G j i q) i
    have increase:Tendsto k (l:Filter ℕ) atTop:=by
      apply Filter.tendsto_atTop.mpr
      intro N
      filter_upwards [finer (eventually_ge_atTop N),ev N] with i big yes
      exact Nat.le_findGreatest big yes
    have ok:∀ᶠ i in (l:Filter ℕ),∃q,G (k i) i q:=(ev 0).mono fun i yes=>Nat.findGreatest_spec (P:=fun j=>∃q,G j i q) (Nat.zero_le i) yes
    let q:=fun i=>if good:∃v,G (k i) i v then good.choose else p i
    have result:∀ᶠ i in (l:Filter ℕ),G (k i) i (q i):=ok.mono fun i yes=>by dsimp only [q];rw [dite_eq_left yes];exact yes.choose_spec
    have tiny:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have tall:Tendsto (fun i=>(k i:ℝ)) (l:Filter ℕ) atTop:=tendsto_natCast_atTop_atTop.comp increase
    refine ⟨q,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _=>dist_nonneg) (result.mono fun _ f=>f.1.le) (tiny.comp increase)),tendsto_atTop_mono' _ (result.mono fun _ f=>f.2.1.le) tall,result.mono fun _ f=>f.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_one_compact_spatial_window_curvature_witnesses_at_each_threshold_with_finite_intrinsic_budgets_select_one_fixed_singularity_reachable_with_every_prescribed_diverging_normalized_path_budget
