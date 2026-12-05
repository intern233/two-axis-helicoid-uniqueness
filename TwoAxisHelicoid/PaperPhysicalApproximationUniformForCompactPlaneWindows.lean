import TwoAxisHelicoid.PaperAllOuterMaterialGaussNormalsAlongFullSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
theorem compact_window_of_material_point_approximation
    {E M:Type*}[PseudoMetricSpace E](Y:ℕ→M→E)(V:ℕ→Set M){K:Set E}(ck:IsCompact K)
    (hit:∀x∈K,∀r>0,∀ᶠ i:ℕ in atTop,∃q∈V i,dist (Y i q) x<r):
    ∀r>0,∀ᶠ i:ℕ in atTop,∀x∈K,∃q∈V i,dist (Y i q) x<r:=by
  classical
  intro r rp
  obtain ⟨F,cover⟩:=ck.elim_finite_subcover (fun x:K=>ball x.val (r/2)) (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos rp)⟩)
  have finite:∀ᶠ i:ℕ in atTop,∀x∈F,∃q∈V i,dist (Y i q) x.val<r/2:=
    (eventually_all_finset F).mpr fun x _=>hit x x.property (r/2) (half_pos rp)
  filter_upwards [finite] with i available x hx
  obtain ⟨z,hz⟩:=mem_iUnion.mp (cover hx)
  obtain ⟨inF,near⟩:=mem_iUnion.mp hz
  obtain ⟨q,qv,close⟩:=available z inF
  refine ⟨q,qv,(dist_triangle (Y i q) z.val x).trans_lt ?_⟩
  have ne:dist z.val x<r/2:=(dist_comm _ _).trans_lt near
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_window_of_material_point_approximation
