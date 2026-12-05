import TwoAxisHelicoid.PaperEveryContinuousTransverseCartesianSheetOfAnActualOriginalImmersionSatisfiesTheClassicalMinimalGraphEquation
import TwoAxisHelicoid.PaperTheOppositelyOrientedSecondRawSheetHasAnActualContinuousMaterialParametrizationOverTheWholePolarStrip
import TwoAxisHelicoid.OrthogonalMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

/-- The scalar equation belongs to the actual second, oppositely oriented
material sheet in every continuous Cartesian inverse of the polar projection. -/
theorem the_second_oppositely_oriented_original_sheet_is_a_classical_minimal_graph_in_each_cartesian_polar_chart
    {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L:ℝ}{n:ℕ}{ε:ℝ}
    (P:OppositelyOrientedOriginalInterleavingSheets s N a q ℓ L n ε)
    {xy:ℂ→ℝ×ℝ}{U:Set ℂ}(op:IsOpen U)(cxy:ContinuousOn xy U)
    (rangeXY: ∀w∈U, xy w∈otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L)
      (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2))
    (inverse:∀w∈U, ((xy w).1:ℂ)*Complex.exp (((xy w).2:ℂ)*I)=w) :
    ∀w∈U,ContDiffAt ℝ ∞ (P.secondHeight ∘ xy) w ∧ MinimalGraphEquation (P.secondHeight ∘ xy) w:=by
  let Z:=fun v=>P.first.T (a • s.position v-a • s.position q)
  let Z₀:=fun v=>a • s.position v-a • s.position q
  have emb:IsEmbedding Z:=P.first.T.toHomeomorph.isEmbedding.comp
    ((Homeomorph.subRight (a • s.position q)).isEmbedding.comp ((Homeomorph.smulOfNeZero a ap.ne').isEmbedding.comp s.closedEmbedding.isEmbedding))
  have reg (v:s.carrier):RegularImmersionChart Z (chartAt ℂ v):=by
    let e:=chartAt ℂ v
    have reg₀:RegularImmersionChart Z₀ e:=by
      simpa only [Z₀,smul_sub] using regular_chart_positive_dilation (s.regular_charts v) ap (s.position q)
    intro w hw
    refine ⟨P.first.T.contDiff.contDiffAt.comp w (reg₀ w hw).1,?_⟩
    change Injective (fderiv ℝ (P.first.T ∘ (Z₀ ∘ e.symm)) w)
    rw [P.first.T.comp_fderiv]
    exact P.first.T.injective.comp (reg₀ w hw).2
  have minimal(v:s.carrier):coordinateMeanCurvature (Z ∘ (chartAt ℂ v).symm) ((chartAt ℂ v) v)=0:=by
    have min₀:=coordinate_minimal_dilation_translation ap.ne' (s.position q) (s.minimal v)
    simpa only [Z,zero_add,smul_sub,Function.comp_def] using coordinate_minimal_orthogonal_affine P.first.T P.first.graph.orthogonal 0 min₀
  obtain ⟨_,norm⟩:=a_geometric_unit_normal_on_the_actual_raw_image_is_a_tube_unit_normal_in_each_original_chart s normal
  obtain ⟨ψ,cψ,spec,_,_⟩:=the_second_oppositely_oriented_sheet_is_an_actual_continuous_material_parametrization_on_the_whole_strip ap P
  intro z hz
  have cc:= (cxy z hz).continuousAt (op.mem_nhds hz)
  have strip:= (otherHalfBandStrip_isOpen _ _ _ _).mem_nhds (rangeXY z hz)
  let p:=ψ (xy z)
  let N':=coordinateToEuclidean (P.first.T (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position p)))))
  have norm':TubeUnitNormalAt Z p N':=the_true_tube_unit_normal_is_preserved_by_an_actual_dilation_translation_and_orthogonal_frame
    (norm p) P.first.T P.first.graph.orthogonal ap (a • s.position q)
  have trans:N' 2≠0:=by
    have h:= (spec (xy z) (rangeXY z hz)).2.2
    intro e
    change P.first.T (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position p)))) 2=0 at e
    change _*P.first.T (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position p)))) 2<0 at h
    rw [e,mul_zero] at h; exact lt_irrefl _ h
  apply a_continuous_transverse_material_cartesian_sheet_of_an_embedded_minimal_immersion_is_a_classical_minimal_graph
    emb reg minimal (p:=ψ ∘ xy) norm' trans (((cψ _ (rangeXY z hz)).continuousAt strip).comp cc)
    (((P.data.2.2.1 _ (rangeXY z hz)).continuousAt strip).comp cc)
  filter_upwards [op.mem_nhds hz] with w hw
  change Z (ψ (xy w))=euclideanGraph (P.secondHeight ∘ xy) w
  refine ((spec _ (rangeXY w hw)).2.1).trans ?_
  have eq:spatialGraphProjection 0 1 (otherHalfBandMap ((xy w).1,(xy w).2,P.secondHeight (xy w)))=w:=
    (spatialGraphProjection_otherHalfBandMap _).trans (inverse w hw)
  ext j
  fin_cases j
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq
  · rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_second_oppositely_oriented_original_sheet_is_a_classical_minimal_graph_in_each_cartesian_polar_chart
