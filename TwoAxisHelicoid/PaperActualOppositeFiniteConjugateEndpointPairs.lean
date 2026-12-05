import TwoAxisHelicoid.PaperPhysicalAxialTurnPreservesConnectedSections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Metric Topology Matrix
open scoped Topology RealInnerProductSpace
/-- A Schwarz rotation with reversed unit normal preserves the physical
tilt to its own axis, including the spatial radial weight. -/
theorem true_axis_turn_preserves_weighted_conjugate_tilt
    {m:E3}(axis:m=e1 ∨ m=e3)(y n:E3):
    let H:=trueMaterialAxisHalfTurn m
    (1+‖H y‖)*‖coordinateToEuclidean (surfaceCartesianEquiv (-H n) ⨯₃ surfaceCartesianEquiv m)‖=
      (1+‖y‖)*‖coordinateToEuclidean (surfaceCartesianEquiv n ⨯₃ surfaceCartesianEquiv m)‖:=by
  intro H
  let Q:=cartesianTrueMaterialAxisHalfTurn m
  obtain ⟨hm,_,_,cart,cross⟩:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  have fixed:Q (surfaceCartesianEquiv m)=surfaceCartesianEquiv m:=(cart m).symm.trans (congrArg surfaceCartesianEquiv hm)
  have action(z:RawSpatialCoordinates):coordinateToEuclidean (Q z)=H (coordinateToEuclidean z):=
    congrArg coordinateToEuclidean (cart (coordinateToEuclidean z)).symm
  have flip:surfaceCartesianEquiv (-H n) ⨯₃ surfaceCartesianEquiv m= -Q (surfaceCartesianEquiv n ⨯₃ surfaceCartesianEquiv m):=by
    rw [map_neg,cart,cross,fixed]
    simp
  rw [flip,map_neg,norm_neg,action,H.norm_map,H.norm_map]

/-- Both finite coordinate ends are approached simultaneously by an
actual reflected pair with equal radii and equal weighted tilt. -/
theorem true_axis_involution_pairs_every_finite_conjugate_endpoint
    {F:Type*}{m:E3}(axis:m=e1 ∨ m=e3) [TopologicalSpace F](e:F≃ₜF)
    (x n:F→E3)(v:F→ℝ)(a:ℝ)
    (moves:∀q,x (e q)=trueMaterialAxisHalfTurn m (x q) ∧
      n (e q)= -trueMaterialAxisHalfTurn m (n q) ∧ v (e q)+v q=2*a)
    {b:ℝ}(boundary:b∈closure (range v))(missing:b∉range v)
    (approach:∀R ε δ:ℝ,0<ε→0<δ→∃q:F,|v q-b|<δ ∧ R<‖x q‖ ∧
      (1+‖x q‖)*‖coordinateToEuclidean (surfaceCartesianEquiv (n q) ⨯₃ surfaceCartesianEquiv m)‖<ε):
    2*a-b ∈closure (range v) ∧ 2*a-b∉range v ∧
    ∀R ε δ:ℝ,0<ε→0<δ→∃q:F,|v q-b|<δ ∧ |v (e q)-(2*a-b)|<δ ∧ R<‖x q‖ ∧ ‖x (e q)‖=‖x q‖ ∧
      (1+‖x q‖)*‖coordinateToEuclidean (surfaceCartesianEquiv (n q) ⨯₃ surfaceCartesianEquiv m)‖<ε ∧
      (1+‖x (e q)‖)*‖coordinateToEuclidean (surfaceCartesianEquiv (n (e q)) ⨯₃ surfaceCartesianEquiv m)‖<ε:=by
  let J:=fun t:ℝ=>2*a-t
  have closed:Continuous J:=continuous_const.sub continuous_id
  have maps:MapsTo J (range v) (range v):=by
    rintro _ ⟨q,rfl⟩
    exact ⟨e q,by dsimp [J];linarith [(moves q).2.2]⟩
  refine ⟨maps.closure closed boundary,?_,?_⟩
  · rintro ⟨q,hq⟩
    exact missing ⟨e q,by linarith [(moves q).2.2]⟩
  · intro R ε δ ep dp
    obtain ⟨q,near,far,small⟩:=approach R ε δ ep dp
    obtain ⟨pos,normal,coord⟩:=moves q
    have diff:v (e q)-(2*a-b)= -(v q-b):=by linarith
    exact ⟨q,near,by simpa only [diff,abs_neg] using near,far,by rw [pos,LinearIsometryEquiv.norm_map],small,
      by rw [pos,normal,true_axis_turn_preserves_weighted_conjugate_tilt axis];exact small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axis_turn_preserves_weighted_conjugate_tilt
#print axioms TwoAxisHelicoid.Paper.true_axis_involution_pairs_every_finite_conjugate_endpoint
