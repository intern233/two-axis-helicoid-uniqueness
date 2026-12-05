import TwoAxisHelicoid.PaperTheOriginalProjectionOntoThePlaneOfItsTwoActualLinesIsProperWheneverItsThirdAxisConesAreEmpty
import TwoAxisHelicoid.PaperAnyLinearPhysicalHeightObeysTheMinimumPrincipleOnActualCompactPieces
import TwoAxisHelicoid.OneEndedBallExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- The true two-axis projection is the restriction of this fixed real-linear
orthogonal projection of the surrounding physical Euclidean space. -/
def physicalTwoAxisAmbientProjection : E3→L[ℝ]ℂ :=
  let coord:=fun j:Fin 3=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).comp surfaceCartesianEquiv.toContinuousLinearMap
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((coord 0).prod (coord 2))

/-- The punctured torus has one end and the actual projection is harmonic.
Accordingly the strict exterior of every cylinder is connected, even if
the chosen cylinder contains critical points of the projected radius. -/
theorem every_exterior_of_the_actual_proper_two_axis_projection_is_connected
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (proper:IsProperMap (physicalTwoAxisPlaneProjection s))(r:ℝ):
    IsConnected {q:s.carrier|r<‖physicalTwoAxisPlaneProjection s q‖}:=by
  let P:=physicalTwoAxisPlaneProjection s
  let X:=coordinateToEuclidean ∘ s.position
  let Q:=physicalTwoAxisAmbientProjection
  have restriction(q:s.carrier):Q (X q)=P q:=rfl
  have unbounded(C:ℝ):∃q:s.carrier,C<‖P q‖:=by
    obtain ⟨q,eq⟩:=horizontal (|C|+1)
    refine ⟨q,?_⟩
    have bound:=Complex.abs_re_le_norm (P q)
    change |s.position q 0|≤_ at bound
    rw [eq] at bound
    change abs (|C|+1)≤_ at bound
    rw [abs_of_pos (by positivity)] at bound
    linarith [le_abs_self C]
  refine ⟨unbounded r,?_⟩
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  have sub:IsCompact {q:s.carrier|‖P q‖≤r}:=by
    convert proper.isCompact_preimage (isCompact_closedBall (0:ℂ) r) using 1
    ext q
    exact mem_closedBall_zero_iff.symm
  apply one_ended_superlevel_preconnected (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus s.modelTorus) s.topologicalType)
    proper.continuous.norm r sub
  intro K compact boundary p kp
  have notAll:K≠univ:=by
    obtain ⟨C,cap⟩:=(compact.image proper.continuous).isBounded.subset_closedBall (0:ℂ)
    obtain ⟨q,far⟩:=unbounded C
    intro eq
    exact far.not_ge (mem_closedBall_zero_iff.mp (cap ⟨q,eq ▸ mem_univ q,rfl⟩))
  obtain ⟨z,fz⟩:=nonempty_frontier_iff.mpr ⟨⟨p,kp⟩,notAll⟩
  let H:E3→L[ℝ]ℝ:=-((innerSL ℝ (P p)).comp Q)
  have edge(q:s.carrier)(fq:q∈frontier K):-(‖P p‖*r)≤H (X q):=by
    change -_≤ -inner ℝ (P p) (Q (X q))
    rw [restriction,neg_le_neg_iff]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (boundary q fq) (norm_nonneg _))
  have inK:z∈K:=compact.isClosed.closure_eq ▸ frontier_subset_closure (s:=K) fz
  have cap:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s H compact
    ⟨z,inK,edge z fz⟩ (fun q qk no=>edge q ⟨subset_closure qk,no⟩) p kp
  change -_≤ -inner ℝ (P p) (Q (X p)) at cap
  rw [restriction,neg_le_neg_iff,real_inner_self_eq_norm_sq,pow_two] at cap
  by_cases zero:‖P p‖=0
  · rw [zero];exact (norm_nonneg _).trans (boundary z fz)
  · exact le_of_mul_le_mul_left cap (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exterior_of_the_actual_proper_two_axis_projection_is_connected
