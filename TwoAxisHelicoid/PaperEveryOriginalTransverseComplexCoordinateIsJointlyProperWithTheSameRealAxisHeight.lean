import TwoAxisHelicoid.PaperTransverseComplexHeightAndOneRealAxisHeightControlTheWholeEuclideanPosition
import TwoAxisHelicoid.PaperAllOriginalMaterialSamplesObeyTheUniformSharpAxialHeightBoundForTheSignedVector
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Matrix InnerProductSpace Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- One radius works for every transverse unit direction and every
actual material sample above that radius, with universal constant four. -/
theorem the_real_physical_axis_height_and_each_transverse_complex_height_jointly_control_the_genuine_spatial_radius
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)

    (rc:Continuous (coordinateToEuclidean ∘ R))(unitR:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    ∃r>0,∀q:s.carrier,r≤‖X q‖ → ∀u:E3,‖u‖=1 → inner ℝ m u=0 →
      ‖X q‖≤4*(|inner ℝ m (X q)| + ‖((inner ℝ u (X q):ℝ):ℂ)+I*((inner ℝ u (V q):ℝ):ℂ)‖):=by
  intro X V
  have unit:‖m‖=1:=by rcases axis with rfl|rfl <;> rw [←sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0≤(1:ℝ)),←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] <;> norm_num [e1,e3,dotProduct,Fin.sum_univ_three]
  obtain ⟨r,rp,bound⟩:=the_true_signed_vector_quarter_turn_remainder_is_uniformly_bounded_by_the_absolute_axial_height
    s hs normal hT no horizontal vertical axis common ck Y R law rc unitR orthR (1/2:ℝ) (by norm_num)
  refine ⟨r,rp,?_⟩
  intro q far u uu perp
  have pos:=rp.trans_le far
  apply a_signed_quarter_turn_error_bound_gives_proper_mixed_real_and_complex_projected_coordinates m u (X q) (V q) (coordinateToEuclidean (R q)) unit uu perp
  let rem:=V q+originalPoleOrientationSign m (coordinateToEuclidean (R q)) • originalPhysicalPlaneQuarterTurn m (X q)
  have b:=bound q far
  change ‖‖X q‖⁻¹ • rem‖ < |inner ℝ (‖X q‖⁻¹ • X q) m| + 1/2 at b
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr pos),
    ←div_eq_inv_mul,←div_eq_inv_mul,real_inner_comm m (X q)] at b
  change ‖rem‖≤_
  field_simp [pos.ne'] at b
  nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_real_physical_axis_height_and_each_transverse_complex_height_jointly_control_the_genuine_spatial_radius
