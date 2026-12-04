import TwoAxisHelicoid.PaperRegularLeafDiskTangent
import TwoAxisHelicoid.PaperQuadraticDecayGlobalTilt
import TwoAxisHelicoid.PaperSingleLeafGlobalDiskParameter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The common speed of an orthogonal equal length pair gives the
exact norm on all input directions. -/
theorem complex_linear_parameter_conformal_speed {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A:ℂ→L[ℝ] F)(orth:inner ℝ (A 1) (A I)=0)(equal:‖A 1‖=‖A I‖)(v:ℂ):
    ‖A v‖=‖A 1‖*‖v‖:=by
  have expan:v=v.re • (1:ℂ)+v.im • I:=by apply Complex.ext <;> simp
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  conv_lhs => rw [expan,map_add,map_smul,map_smul,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth]
  rw [norm_smul,norm_smul,mul_pow,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,←equal,
    Complex.sq_norm,Complex.normSq_apply]
  ring

/-- A low leaf in a conformal parametrization has uniform two-sided
singular-value bounds for its projected differential, provided the
ambient height is small enough for the scale invariant slope estimate. -/
theorem conformal_disk_projection_singular_bounds
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3}(reg:x∈L\S)(Z:ℂ→E3)(m:E3)(P:E3→L[ℝ]ℂ)
    (np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (leaf:∀z∈complexUnitDisk,Z z∈A.leaf x)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    {K:ℝ}(tilt:∀y∈A.leaf x,∀u∈A.tangentPlane y,‖y‖*|inner ℝ (coordinateToEuclidean u) m|≤
       (K*inner ℝ y m)*‖coordinateToEuclidean u‖)
    {z:ℂ}(hz:z∈complexUnitDisk)(nz:Z z≠0)(low:2*K*inner ℝ (Z z) m≤‖Z z‖):
    ContDiffAt ℝ ∞ (P ∘ Z) z ∧ ∃b:ℝ,0<b ∧ ∀v:ℂ,(b/2)*‖v‖≤‖fderiv ℝ (P ∘ Z) z v‖ ∧
      ‖fderiv ℝ (P ∘ Z) z v‖≤b*‖v‖:=by
  let B:=fderiv ℝ Z z
  let X:=surfaceCartesianEquiv ∘ Z
  have xs(w:ℂ)(hw:w∈complexUnitDisk):ContDiffAt ℝ ∞ X w:=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo w hw).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj j))).contDiffAt
  have zs(w:ℂ)(hw:w∈complexUnitDisk):ContDiffAt ℝ ∞ Z w:=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp w (xs w hw) using 1
    exact (funext (fun t=>surfaceEuclidean_toCartesian (Z t))).symm
  have lx(w:ℂ)(hw:w∈complexUnitDisk):coordinateToEuclidean (X w)∈A.leaf x:=by
    simpa only [X,comp_apply,surfaceEuclidean_toCartesian] using leaf w hw
  have tan:=raw_regular_leaf_disk_tangent finer A regular reg X isOpen_ball xs lx hz
  have d:HasFDerivAt Z B z:=(zs z hz).differentiableAt (by simp) |>.hasFDerivAt
  have dx:=surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z d
  have dp:=P.hasFDerivAt.comp z d
  have bp:0<‖B 1‖:=norm_pos_iff.mpr (by
    intro e
    exact one_ne_zero ((geo z hz).2.2 (e.trans B.map_zero.symm)))
  refine ⟨P.contDiff.contDiffAt.comp z (zs z hz),‖B 1‖,bp,?_⟩
  intro v
  have u:surfaceCartesianEquiv (B v)∈A.tangentPlane (Z z):=by
    have t:=tan ⟨v,rfl⟩
    change fderiv ℝ X z v∈A.tangentPlane (coordinateToEuclidean (X z)) at t
    rw [show fderiv ℝ X z=surfaceCartesianEquiv.toContinuousLinearMap.comp B from dx.fderiv] at t
    change surfaceCartesianEquiv (B v)∈A.tangentPlane (coordinateToEuclidean (surfaceCartesianEquiv (Z z))) at t
    rwa [surfaceEuclidean_toCartesian] at t
  have est:=tilt (Z z) (leaf z hz) _ u
  rw [surfaceEuclidean_toCartesian] at est
  have speed:=complex_linear_parameter_conformal_speed B (geo z hz).2.1.1 (geo z hz).2.1.2 v
  have hb:2*|inner ℝ (B v) m|≤‖B v‖:=by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nz)
    nlinarith [mul_le_mul_of_nonneg_right low (norm_nonneg (B v))]
  rw [dp.fderiv,ContinuousLinearMap.comp_apply]
  refine ⟨?_,(np _).trans_eq speed⟩
  linarith [split (B v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complex_linear_parameter_conformal_speed
#print axioms TwoAxisHelicoid.Paper.conformal_disk_projection_singular_bounds
