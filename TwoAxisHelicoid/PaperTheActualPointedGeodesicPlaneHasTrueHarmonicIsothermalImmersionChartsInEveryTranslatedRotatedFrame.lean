import TwoAxisHelicoid.PaperRegularSquaredSpatialRadiusCoordinatesOfTheActualPointedPlaneGiveAProperlyEmbeddedWholePlane
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The physical map in any translated and rotated frame has genuine harmonic
isothermal immersion germs which carry the full parameter neighbourhood filter. -/
theorem CenteredOriginalPlaneCharts.affine_physical_germs
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(O:E3≃ₗᵢ[ℝ]E3)(t:E3)(u:ℂ):
    ∃c:ℂ→ℂ,c 0=u ∧ Filter.map c (𝓝 0)=𝓝 u ∧
      let Y:=fun w=>O (F (c w))+t
      HarmonicAt Y 0 ∧ (⟪fderiv ℝ Y 0 1,fderiv ℝ Y 0 I⟫=0 ∧ ‖fderiv ℝ Y 0 1‖=‖fderiv ℝ Y 0 I‖) ∧ Injective (fderiv ℝ Y 0):=by
  classical
  let Q:=A.disk u
  let D:=ball (0:ℂ) (A.radius u)
  let p:D:=⟨0,mem_ball_self (A.positive u)⟩
  let G:=A.parameter u
  let c:=fun z:ℂ=>if h:z∈D then G ⟨z,h⟩ else u
  have fac(x:D):c x=G x:=by simp [c,x.property]
  have cz:c 0=u:=(fac p).trans (A.center u)
  have nh:Filter.map c (𝓝 0)=𝓝 u:=by
    have eq:Filter.map (Subtype.val:D→ℂ) (𝓝 p)=𝓝 0:=isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq p
    rw [←eq,Filter.map_map,show c ∘ (Subtype.val:D→ℂ)=G from funext fac,(A.open_embedding u).map_nhds_eq,A.center u]
  refine ⟨c,cz,nh,?_⟩
  let X:=coordinateToEuclidean ∘ Q.position
  have hz:0∈ball (0:ℂ) Q.radius:=mem_ball_self Q.positive
  have h:=Q.harmonic 0 hz
  have d:=h.1.differentiableAt two_ne_zero
  have dx:fderiv ℝ X 0=coordinateToEuclidean.comp (fderiv ℝ Q.position 0):=(coordinateToEuclidean.hasFDerivAt.comp 0 d.hasFDerivAt).fderiv
  obtain ⟨len,ortho⟩:=(conformalCoordinateDerivatives_iff_dot d).mp (Q.conformal 0 hz)
  have iso:⟪fderiv ℝ X 0 1,fderiv ℝ X 0 I⟫=0 ∧ ‖fderiv ℝ X 0 1‖=‖fderiv ℝ X 0 I‖:=by
    rw [dx]
    constructor
    · rw [inner_eq_dot];exact ortho
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot];exact len
  have inj:Injective (fderiv ℝ X 0):=dx ▸ surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 hz)
  obtain ⟨ha,metric,imm⟩:=rotated_physical_harmonic_conformal_immersion O (h.comp_CLM coordinateToEuclidean) iso inj
  let V:=O ∘ X
  let W:=fun z=>V z+t
  have germ:(fun w=>O (F (c w))+t)=ᶠ[𝓝 0] W:=by
    filter_upwards [isOpen_ball.mem_nhds p.property] with z hz
    exact congrArg (fun v=>O v+t) ((congrArg F (fac ⟨z,hz⟩)).trans (A.factor u ⟨z,hz⟩))
  have dw:fderiv ℝ W 0=fderiv ℝ V 0:=((ha.1.differentiableAt two_ne_zero).hasFDerivAt.add_const t).fderiv
  change HarmonicAt _ 0 ∧ _
  refine ⟨(harmonicAt_congr_nhds germ).mpr (ha.add (harmonicAt_const t)),?_⟩
  rw [germ.fderiv_eq,dw]
  exact ⟨metric,imm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.affine_physical_germs
