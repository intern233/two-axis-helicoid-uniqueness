import TwoAxisHelicoid.PaperTheActualFixedFrameOrderedOriginalSpiralCanBeChosenArbitrarilyThinOnAnyPrescribedInitialRadialWindowAndKeepsThatSameMaterialOnEveryAdmissibleFartherContinuation
import TwoAxisHelicoid.PaperPlaneNormalLimitsAtAllPositiveScales

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Uniformize the individual physical position/normal tests on each compact
disk while retaining exactly the supplied plane and its orientation. -/
theorem a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane
    {T:Type*}(X N:T→E3){n:E3}(unit:‖n‖=1)(fixed:originalPlaneNormalLimitAtAllScales X N n):
    SamplesOriginalCentralPlanesAtVanishingScales X N (fun _=>n):=by
  refine ⟨fun _=>unit,?_⟩
  intro R ε ep
  let K:=closedBall (0:E3) R ∩ {x:E3|inner ℝ x n=0}
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨S,sub,finite,cover⟩:=ck.finite_cover_balls (half_pos ep)
  have hit(x:E3)(inside:x∈S):∀ᶠ a in 𝓝[>] (0:ℝ),∃p:T,dist (a • X p) x<ε/2 ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε):=by
    obtain ⟨δ,δp,samples⟩:=fixed x (sub inside).2 (ε/2) ε (half_pos ep) ep
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT δp) samples
  filter_upwards [finite.eventually_all.mpr hit] with a all x bound height
  obtain ⟨y,ys,yx⟩:=mem_iUnion₂.mp (cover (show x∈K from ⟨mem_closedBall_zero_iff.mpr bound,height⟩))
  obtain ⟨p,near,good⟩:=all y ys
  have dist':dist y x<ε/2:=by rw [dist_comm];exact yx
  exact ⟨p,(dist_triangle _ y _).trans_lt (by linarith),good⟩

/-- The actual ordered multi-turn seed can be placed in the exact limiting
plane on every sufficiently large scale. No rotation or moving-frame change
is made after choosing the scale or the number of turns. -/
theorem the_same_fixed_physical_plane_of_an_original_end_supports_genuine_arbitrarily_thin_ordered_multiturn_initial_rectangles_at_every_sufficiently_large_scale
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){n:E3}(unit:‖n‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) n)
    {lo hi B ε:ℝ}(lp:0<lo)(base:1∈Icc lo hi)(turn:1≤B)(ep:0<ε):
    ∃δ>0,∀a∈Ioo (0:ℝ) δ,HasOrderedCentralOriginalSpiral s N a lo hi B ε n n unit:=by
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ unit fixed
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have positive(i:ℕ):0<e i:=by dsimp [e];positivity
  choose a bound miss using fun i:ℕ=>bad (e i) (positive i)
  have tiny:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(bound i).1.le) (fun i=>(bound i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a (fun i=>(bound i).1) tiny
  have flat:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice tendsto_const_nhds
  obtain ⟨δ,δp,event⟩:=D.every_unmarked_raw_blowdown_has_an_actual_original_embedded_material_spiral_over_each_full_central_annular_rectangle_at_arbitrarily_small_height normal flat lp base turn ep
  obtain ⟨i,G,emb,geom,order,all⟩:=event.exists
  apply miss (f i)
  exact ⟨δ,δp,G,emb,fun z hz=>⟨(geom z hz).1,(geom z hz).1.trans_le (min_le_right _ _),(geom z hz).2⟩,order,all⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_fixed_physical_plane_of_an_original_end_supports_genuine_arbitrarily_thin_ordered_multiturn_initial_rectangles_at_every_sufficiently_large_scale
