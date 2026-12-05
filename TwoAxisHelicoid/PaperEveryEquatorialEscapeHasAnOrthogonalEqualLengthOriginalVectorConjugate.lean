import TwoAxisHelicoid.PaperAllOriginalMaterialSamplesObeyTheUniformSharpAxialHeightBoundForTheSignedVector
import TwoAxisHelicoid.PaperPhysicalQuarterTurnAndEquatorialVectorLimitsControlNormAndScalarProduct
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem actual_equatorial_escapes_have_asymptotically_equal_orthogonal_complete_vector_conjugates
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
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    {ι:Type*}{l:Filter ι}(q:ι→s.carrier)
    (escape:Tendsto (fun i=>‖coordinateToEuclidean (s.position (q i))‖) l atTop)
    (height:Tendsto (fun i=>inner ℝ ((‖coordinateToEuclidean (s.position (q i))‖)⁻¹ • coordinateToEuclidean (s.position (q i))) m) l (𝓝 0)):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    let a:=fun i=>(‖X (q i)‖)⁻¹
    Tendsto (fun i=>a i • V (q i)+originalPoleOrientationSign m (coordinateToEuclidean (R (q i))) • originalPhysicalPlaneQuarterTurn m (a i • X (q i))) l (𝓝 0) ∧
      Tendsto (fun i=>‖V (q i)‖/‖X (q i)‖) l (𝓝 1) ∧
      Tendsto (fun i=>inner ℝ (X (q i)) (V (q i))/(‖X (q i)‖^2)) l (𝓝 0):=by
  intro X V a
  let sig:=fun i=>originalPoleOrientationSign m (coordinateToEuclidean (R (q i)))
  have linear:=the_true_signed_vector_quarter_turn_remainder_is_uniformly_bounded_by_the_absolute_axial_height
    s hs normal hT no horizontal vertical axis common ck Y R law rc unitR orthR
  have ec:Tendsto (fun i=>a i • V (q i)+sig i • originalPhysicalPlaneQuarterTurn m (a i • X (q i))) l (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨r,_,bound⟩:=linear (ε/2) (half_pos ep)
    have hsmall:=height.abs.eventually_lt_const (show |(0:ℝ)| < ε/2 by rw [abs_zero];exact half_pos ep)
    filter_upwards [escape.eventually_ge_atTop r,hsmall] with i far tiny
    rw [dist_zero_right]
    have b:=bound (q i) far
    change ‖a i • (V (q i)+sig i • originalPhysicalPlaneQuarterTurn m (X (q i)))‖ < |inner ℝ (a i • X (q i)) m| + ε/2 at b
    rw [smul_add,smul_comm (a i) (sig i),←map_smul] at b
    change |inner ℝ (a i • X (q i)) m| < ε/2 at tiny
    linarith
  have mu:‖m‖=1:=by rcases axis with rfl|rfl <;> rw [←sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0≤(1:ℝ)),←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] <;> norm_num [e1,e3,dotProduct,Fin.sum_univ_three]
  have pos:∀ᶠ i in l,0<‖X (q i)‖:=escape.eventually_gt_atTop 0
  have unitX:∀ᶠ i in l,‖a i • X (q i)‖=1:=by
    filter_upwards [pos] with i far
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr far.le)];exact inv_mul_cancel₀ far.ne'
  obtain ⟨sizes,dot⟩:=vanishing_equatorial_signed_remainder_forces_unit_conjugate_norm_and_zero_scalar_product
    (fun i=>a i • X (q i)) (fun i=>a i • V (q i)) (fun i=>coordinateToEuclidean (R (q i))) m mu unitX height ec
  refine ⟨ec,sizes.congr ?_,dot.congr ?_⟩
  · intro i
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),div_eq_inv_mul]
  · intro i
    rw [real_inner_smul_left,real_inner_smul_right,div_eq_inv_mul]
    dsimp only [a];rw [←mul_assoc,←sq,inv_pow]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_equatorial_escapes_have_asymptotically_equal_orthogonal_complete_vector_conjugates
