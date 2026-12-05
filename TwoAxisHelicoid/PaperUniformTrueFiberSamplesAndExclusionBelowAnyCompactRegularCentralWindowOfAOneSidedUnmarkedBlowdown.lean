import TwoAxisHelicoid.PaperContinuousLowestPhysicalSectionsOnCompactWindowsFromClosedFibersAndLocalThroughPointSheets
import TwoAxisHelicoid.PaperEveryHeightOfTheTruePhysicalSupportOfAnArbitraryUnmarkedBlowdownIsAnActualEntireFlatPlane
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem regular_plane_windows_carry_through_seed_local_sections_on_every_compact_base_piece
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    {K:Set E3}(comp:IsCompact K)(free:∀w∈K,inner ℝ w n=0 ∧ w∉D.P):
    let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀x∈K,∃r>0,∀ε>0,∃d>0,∀ᶠ i in (D.l:Filter ℕ),∀w∈K∩closedBall x r,∀b:ℝ,|b|<d→w+b • n∈range (Z i)→
      ∃g:E3→ℝ,ContinuousOn g (K∩closedBall x r) ∧ g w=b ∧ ∀y∈K∩closedBall x r,|g y|<ε ∧ y+g y • n∈range (Z i):=by
  intro Z x xk
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨O,op,xo,chart⟩:=each_regular_point_of_a_flat_blowdown_plane_has_a_physical_window_carrying_uniform_true_graphs_from_any_seed_on_any_compact_planar_piece s (fun p:s.carrier=>N (coordinateToEuclidean (s.position p))) nc unit orth D.finer D.atlas D.regular D.hits D.outside flat x (free x xk).1 (free x xk).2
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds xo)
  refine ⟨r/2,half_pos rp,?_⟩
  apply chart (K∩closedBall x (r/2)) (comp.inter_right isClosed_closedBall) (inter_subset_right.trans ((closedBall_subset_ball (half_lt_self rp)).trans inside))
  exact fun y hy=>(free y hy.1).1

theorem every_compact_regular_base_piece_has_uniform_actual_normal_fiber_samples_at_arbitrarily_small_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    {K:Set E3}(comp:IsCompact K)(free:∀w∈K,inner ℝ w n=0 ∧ w∉D.P){ε:ℝ}(ep:0<ε):
    let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ᶠ i in (D.l:Filter ℕ),∀w∈K,∃h:ℝ,|h|<ε ∧ w+h • n∈range (Z i):=by
  intro Z
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  let pred:=fun i (w:E3)=>w∈K→∃h:ℝ,|h|<ε ∧ w+h • n∈range (Z i)
  obtain ⟨O,_,inside,all⟩:=compact_eventual_physical_neighborhood comp pred (by
    intro x xk
    obtain ⟨r,rp,window⟩:=D.regular_plane_windows_carry_through_seed_local_sections_on_every_compact_base_piece flat comp free x xk
    obtain ⟨d,dp,charts⟩:=window ε ep
    have initial:=every_regular_point_of_a_true_flat_level_has_actual_material_in_its_exact_normal_fiber_at_arbitrarily_small_heights s normal D.finer D.atlas D.regular D.hits D.outside flat (free x xk).1 (free x xk).2 d dp
    refine ⟨r,rp,?_⟩
    filter_upwards [initial,charts] with i first field
    obtain ⟨p,b,bh,atx⟩:=first
    obtain ⟨g,_,_,graph⟩:=field x ⟨xk,mem_closedBall_self rp.le⟩ b bh ⟨p,atx⟩
    exact fun w near wk=>⟨g w,graph w ⟨wk,ball_subset_closedBall near⟩⟩)
  exact all.mono (fun _ h w wk=>h w (inside wk) wk)

theorem a_compact_window_below_a_one_sided_plane_of_the_true_support_eventually_contains_no_original_material
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(unit:‖n‖=1)
    (side:∀y∈D.L,0 ≤ inner ℝ y n){K:Set E3}(comp:IsCompact K)(level:∀w∈K,inner ℝ w n=0){d:ℝ}(dp:0<d):
    let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ᶠ i in (D.l:Filter ℕ),∀w∈K,∀h∈Icc (-1:ℝ) (-d),w+h • n∉range (Z i):=by
  intro Z
  let f:E3×ℝ→E3:=fun p=>p.1+p.2 • n
  let W:=f '' (K ×ˢ Icc (-1:ℝ) (-d))
  have compact:IsCompact W:=(comp.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))
  have miss(x:E3)(wx:x∈W):x∉D.L:=by
    rintro xl
    obtain ⟨⟨w,h⟩,mem,rfl⟩:=wx
    have l:=side _ xl
    change 0 ≤ inner ℝ (w+h • n) n at l
    rw [inner_add_left,level _ mem.1,real_inner_smul_left,real_inner_self_eq_norm_sq,unit] at l
    have hq:h≤ -d:=mem.2.2
    linarith only [l,hq,dp]
  obtain ⟨O,_,sub,all⟩:=compact_eventual_physical_neighborhood compact (fun i x=>x∉range (Z i)) (by
    intro x wx
    obtain ⟨V,vn,empty⟩:=D.outside x (miss x wx)
    obtain ⟨r,rp,rv⟩:=Metric.mem_nhds_iff.mp vn
    refine ⟨r,rp,?_⟩
    filter_upwards [empty.filter_mono D.finer] with i abs y within
    rintro ⟨p,rfl⟩
    exact abs p (rv within))
  exact all.mono (fun _ h w wk b bh=>h _ (sub ⟨(w,b),⟨wk,bh⟩,rfl⟩))
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_compact_regular_base_piece_has_uniform_actual_normal_fiber_samples_at_arbitrarily_small_height
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_compact_window_below_a_one_sided_plane_of_the_true_support_eventually_contains_no_original_material
