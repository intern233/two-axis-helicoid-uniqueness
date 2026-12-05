import TwoAxisHelicoid.PaperAnAnchoredMultigraphExcludesEveryHighCurvatureCenterInItsIntermediateEquatorialCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem two_horizontal_and_one_vertical_coordinate_decompose_physical_norm (v:Fin 3→ℝ):
    ‖coordinateToEuclidean v‖^2=‖spatialGraphProjection 0 1 v‖^2+(v 2)^2:=by
  rw [norm_coord_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change v 0^2+v 1^2+v 2^2=(v 0*v 0+v 1*v 1)+v 2^2;ring

/-- A fixed sufficiently horizontal chord in the frame of an actual
macroscopic graph has a uniform reciprocal curvature bound at its other
endpoint, whenever the chord is between the inner and outer scales. -/
theorem any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature :
    ∃η Q:ℝ,0<η ∧ η≤1/64 ∧ 0<Q ∧ ∀s:PaperSurface,∃B>0,∀a>0,∀q p:s.carrier,
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • s.position w
    ∀{ℓ L σ b:ℝ}{N:ℕ}(G:OriginalAnchoredBlowupGraph X Y q ℓ L N σ b),
      let v:=G.T (Y p-Y q)
      let d:=dist (X p) (X q)
      2≤N → 0<ℓ → 0≤σ → σ≤η → 0<d → 2*d<L →
      (4+2*Real.pi*(N:ℝ))*ℓ≤η*d → |v 2|≤η*d →
      a*B+Q*d≤‖X p‖ → η*d*surfaceCurvatureScale Y p<1:=by
  obtain ⟨δ,Q,dp,ds,qp,all⟩:=a_macroscopic_anchored_graph_excludes_high_original_curvature_in_its_intermediate_equatorial_cone
  let η:=δ/16
  have ep:0<η:=div_pos dp (by norm_num)
  have es:η≤1/64:=by dsimp [η];linarith
  refine ⟨η,Q,ep,es,qp,?_⟩
  intro s
  obtain ⟨B,bp,applyCone⟩:=all s
  refine ⟨B,bp,?_⟩
  intro a ap q p X Y ℓ L σ b N G v d turns lp sn ss distpos large inner angle room
  let r:=‖spatialGraphProjection 0 1 v‖
  have phys(w:s.carrier):X w=coordinateToEuclidean (Y w):=(map_smul _ _ _).symm
  have norm:‖coordinateToEuclidean v‖=d:=by
    dsimp only [v,d];rw [orthogonal_coord_norm_eq G.graph.orthogonal,phys,phys,dist_eq_norm,map_sub]
  have rd:r≤d:=(first_two_cartesian_coordinates_norm_le_physical_norm v).trans_eq norm
  have hsq:=two_horizontal_and_one_vertical_coordinate_decompose_physical_norm v
  rw [norm,←sq_abs (v 2)] at hsq
  change d^2=r^2+|v 2|^2 at hsq
  have rn:0≤r:=norm_nonneg _
  have sum:d≤r+|v 2|:=(sq_le_sq₀ distpos.le (add_nonneg rn (abs_nonneg _))).mp (by nlinarith [mul_nonneg rn (abs_nonneg (v 2))])
  have half:d/2≤r:=by nlinarith [mul_le_mul_of_nonneg_right es distpos.le]
  have nn:0≤2*Real.pi*(N:ℝ):=by positivity
  have ℓr:ℓ≤r:=by nlinarith [mul_nonneg nn lp.le,mul_le_mul_of_nonneg_right es distpos.le]
  have cs:σ≤1:=by linarith
  have prod:σ*(2*Real.pi*(N:ℝ)*ℓ)≤2*Real.pi*(N:ℝ)*ℓ:=mul_le_of_le_one_left (mul_nonneg nn lp.le) cs
  have sr:σ*r≤η*d:=mul_le_mul ss rd rn ep.le
  have bound:3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+r)+|v 2|<δ*r:=by
    have hm:=mul_le_mul_of_nonneg_left half dp.le
    dsimp [η] at *;nlinarith [mul_pos dp distpos]
  have inRoom:a*B+Q*r≤‖X p‖:=by linarith [mul_le_mul_of_nonneg_left rd qp.le]
  have result:=applyCone a ap q p G turns lp sn cs ℓr (by linarith:2*r<L) bound inRoom
  have mul:η*d≤δ*r:=by dsimp [η];nlinarith [mul_le_mul_of_nonneg_left half dp.le,mul_pos dp distpos]
  by_cases k:0≤ surfaceCurvatureScale Y p
  · exact (mul_le_mul_of_nonneg_right mul k).trans_lt result
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ep.le distpos.le) (le_of_not_ge k)).trans_lt zero_lt_one
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature

