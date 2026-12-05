import TwoAxisHelicoid.PaperAttachmentAtFirstMergerForcesPhysicalRadialCriticality
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
import TwoAxisHelicoid.PaperIndependentPhysicalScaleForDeepDetachedMaterialGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The very first ambient sphere joining a separated pair on the original
punctured torus has a genuine curvature mark with exactly radial normal.
Its scale is specified by the pair, without choosing a blowdown datum. -/
theorem true_first_connecting_sphere_has_radial_normal_and_curvature_lower_bound
    (s:PaperSurface)(core p:s.carrier)(R:ℝ)(rp:0<R):
    let X:=coordinateToEuclidean ∘ s.position
    ‖X core‖<R→‖X p‖<R→p∉connectedComponentIn (X ⁻¹' ball 0 R) core→
    ∃c:ℝ,R≤c ∧ (∀b:ℝ,p∈connectedComponentIn (X ⁻¹' ball 0 b) core ↔ c<b) ∧
      p∈connectedComponentIn (X ⁻¹' closedBall 0 c) core ∧
      ∃o:s.carrier,‖X o‖=c ∧ o∈closure (connectedComponentIn (X ⁻¹' ball 0 c) core) ∧
        o∈closure ((X ⁻¹' closedBall 0 c)\closure (connectedComponentIn (X ⁻¹' ball 0 c) core)) ∧
        1/2<c*surfaceCurvatureScale s.position o ∧
        ∀N:E3→E3,IsGeometricUnitNormalField s.image N→N (X o)=c⁻¹ • X o ∨ N (X o)= -(c⁻¹ • X o):=by
  intro X x0 p0 missing
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let _ : T4Space s.carrier:=emb.t4Space
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have op(b:ℝ):X ⁻¹' ball 0 b={q|‖X q‖<b}:=Set.ext fun _=>mem_ball_zero_iff
  have cl(b:ℝ):X ⁻¹' closedBall 0 b={q|‖X q‖≤b}:=Set.ext fun _=>mem_closedBall_zero_iff
  have compact(b:ℝ):IsCompact {q|‖X q‖≤b}:=cl b ▸ emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  rw [op] at missing
  obtain ⟨c,cr,cut,closed,o,level,lower,upper⟩:=original_first_reconnection_radius_has_actual_attachment_point
    (fun q=>‖X q‖) emb.continuous.norm compact core p x0 p0 missing
  have cp:=rp.trans_le cr
  obtain ⟨critical,high⟩:=original_first_merger_point_is_radially_critical_and_has_large_curvature s core o c cp level lower upper
  refine ⟨c,cr,(fun b=>by rw [op];exact cut b),by rw [cl];exact closed,
    o,level,by rw [op];exact lower,by rw [cl,op];exact upper,high,?_⟩
  intro N normal
  let e:=chartAt ℂ o
  let z:=e o
  let D:=coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ e.symm) z)
  have eo:o∈e.source:=mem_chart_source ℂ o
  obtain ⟨sm,inj⟩:=s.regular_charts o z (e.map_source eo)
  have linear:Injective D:=surfaceCartesianEquiv.symm.injective.comp inj
  have uy:‖c⁻¹ • X o‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr cp.le),level,inv_mul_cancel₀ cp.ne']
  have radial(v:ℂ):inner ℝ (D v) (c⁻¹ • X o)=0:=by
    have df:=physical_squared_radius_first_derivative (sm.differentiableAt (by simp)) (0:E3) v
    simp only [sub_zero] at df
    change fderiv ℝ (fun w=>‖X (e.symm w)‖^2) z v=2*inner ℝ (X (e.symm (e o))) (D v) at df
    rw [critical,e.left_inv eo] at df
    have eq:inner ℝ (X o) (D v)=0:=by linarith only [show 0=2*inner ℝ (X o) (D v) from df]
    rw [real_inner_smul_right,show inner ℝ (D v) (X o)=0 from (real_inner_comm _ _).trans eq,mul_zero]
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  exact regular_plane_unit_normal_choices linear uy (unit o) radial (orth o)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_first_connecting_sphere_has_radial_normal_and_curvature_lower_bound

