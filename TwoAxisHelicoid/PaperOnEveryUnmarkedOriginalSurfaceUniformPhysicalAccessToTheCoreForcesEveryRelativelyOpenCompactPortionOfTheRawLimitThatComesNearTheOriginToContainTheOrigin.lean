import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusTheGenuineFirstMergerAlternativeIsImpossibleAndEveryFixedCoreCapturesAFixedFractionOfEveryLargeMaterialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
theorem on_any_unmarked_original_surface_every_compact_region_relatively_open_in_a_raw_limit_ball_reaching_a_small_fixed_fraction_of_the_ball_must_contain_the_origin (s:PaperSurface):
    ∃ε>0,∀{a:ℕ→ℝ}(D:RawEndLimit s a){r:ℝ},0<r → ∀{K:Set E3},IsCompact K →
      (∀y∈K∩closedBall 0 r,∀ᶠz in 𝓝 y,z∈D.L → z∈K) →
      ∀{x:E3},x∈D.L → x∈K → ‖x‖<ε*r → (0:E3)∈K:=by
  obtain ⟨o,_⟩:=paper_has_positive_curvature s
  obtain ⟨ε₀,ep,B,bp,conn⟩:=(on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball s o).2.1
  let ε:=min ε₀ 1
  have εp:0<ε:=lt_min ep zero_lt_one
  have ε1:ε≤1:=min_le_right _ _
  have εe:ε≤ε₀:=min_le_left _ _
  refine ⟨ε,εp,?_⟩
  intro a D r rp K ck capture x xl xk dx
  by_contra absent
  obtain ⟨δ,dp,away⟩:=Metric.mem_nhds_iff.mp (ck.isClosed.isOpen_compl.mem_nhds absent)
  let X:=coordinateToEuclidean ∘ s.position
  let Y(i:ℕ)(q:s.carrier):=a i • X q
  let W:=closedBall (0:E3) r
  let C:=K∩W
  let E:=closure ((W∩D.L)\K)
  let O:=(closedBall (0:E3) (δ/2))ᶜ
  have inO:C⊆O:=by
    intro z hz h
    exact away (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (half_lt_self dp))) hz.1
  have sep:Disjoint C E:=Set.disjoint_left.mpr (by
    intro y hy bad
    obtain ⟨z,hz,hz'⟩:=mem_closure_iff_nhds.mp bad _ (capture y hy)
    exact hz'.2 (hz hz'.1.2))
  have split:W∩D.L⊆C∪E:=by
    intro z hz
    by_cases zk:z∈K
    · exact Or.inl ⟨zk,hz.1⟩
    · exact Or.inr (subset_closure ⟨hz,zk⟩)
  obtain ⟨U,uo,cu,_,trap⟩:=captured_connected_pieces_in_compact_window (isCompact_closedBall (0:E3) r) (ck.isClosed.inter isClosed_closedBall) isClosed_closure split sep isClosed_closedBall.isOpen_compl inO Y D.outside
  have er:ε*r≤r:=by simpa using mul_le_mul_of_nonneg_right ε1 rp.le
  have xu:x∈U:=cu ⟨xk,mem_closedBall_zero_iff.mpr (dx.le.trans er)⟩
  have marks:=D.hits x xl (U∩ball 0 (ε*r)) ((uo.inter isOpen_ball).mem_nhds ⟨xu,mem_ball_zero_iff.mpr dx⟩)
  have atCore:Tendsto (fun i=>Y i o) atTop (𝓝 0):=by simpa [Y] using D.shrinks.smul_const (X o)
  have near:=atCore.eventually (ball_mem_nhds 0 (lt_min rp (half_pos dp)))
  obtain ⟨i,tr,⟨q,qu,qb⟩,ob,small⟩:=(trap.and (marks.and (near.and (D.shrinks.eventually_lt_const (div_pos rp bp))))).exists
  let V:=connectedComponentIn ((Y i) ⁻¹' ball 0 r) o
  have ai:=D.atlas.positive i
  have dom:(Y i) ⁻¹' ball 0 r=X ⁻¹' ball 0 (r/a i):=by
    ext u
    simp only [mem_preimage,mem_ball_zero_iff,Y,norm_smul,Real.norm_of_nonneg ai.le]
    rw [lt_div_iff₀ ai,mul_comm]
  have qb':a i*‖X q‖<ε*r:=by simpa only [Y,X,Function.comp_apply,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ai.le] using qb
  have qv:q∈V:=by
    change q∈connectedComponentIn _ o
    rw [dom]
    apply conn _ ((le_div_iff₀ ai).mpr (by linarith only [(lt_div_iff₀ bp).mp small])) q
    rw [←mul_div_assoc,lt_div_iff₀ ai]
    exact (mul_comm (‖X q‖) (a i)) ▸ qb'.trans_le (mul_le_mul_of_nonneg_right εe rp.le)
  have ov:o∈V:=mem_connectedComponentIn (ball_subset_ball (min_le_left _ _) ob)
  have cy:Continuous (Y i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have capped:=tr ((Y i) '' V) (isPreconnected_connectedComponentIn.image _ cy.continuousOn)
    (image_subset_iff.mpr ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)))
    (image_subset_range ..) ⟨Y i q,⟨q,qv,rfl⟩,qu⟩
  exact capped ⟨o,ov,rfl⟩ (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) ob))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_unmarked_original_surface_every_compact_region_relatively_open_in_a_raw_limit_ball_reaching_a_small_fixed_fraction_of_the_ball_must_contain_the_origin
