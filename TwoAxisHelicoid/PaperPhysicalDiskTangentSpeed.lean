import TwoAxisHelicoid.PaperProjectedEmbeddedPathSpeed

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A genuine physical tangent estimate controls the speed in any
harmonic disk parametrizing an atlas leaf. -/
theorem harmonic_leaf_disk_projected_speed
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3}(reg:x∈L\S)(Z:ℂ→E3)(m:E3)(P:E3→L[ℝ]ℂ)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (leaf:∀z∈complexUnitDisk,Z z∈A.leaf x)
    (harm:∀z∈complexUnitDisk,HarmonicAt Z z)
    {z:ℂ}(hz:z∈complexUnitDisk)(tilt:∀v∈A.tangentPlane (Z z),
      2*|inner ℝ (coordinateToEuclidean v) m|≤‖coordinateToEuclidean v‖)
    (v:ℂ):‖fderiv ℝ Z z v‖≤2*‖P (fderiv ℝ Z z v)‖:=by
  let X:=surfaceCartesianEquiv ∘ Z
  have xs(w:ℂ)(hw:w∈complexUnitDisk):ContDiffAt ℝ ∞ X w:=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((harm w hw).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj j))).contDiffAt
  have sz:ContDiffAt ℝ ∞ Z z:=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp z (xs z hz) using 1
    exact (funext (fun t=>surfaceEuclidean_toCartesian (Z t))).symm
  have lx(w:ℂ)(hw:w∈complexUnitDisk):coordinateToEuclidean (X w)∈A.leaf x:=by
    simpa only [X,comp_apply,surfaceEuclidean_toCartesian] using leaf w hw
  have tan:=raw_regular_leaf_disk_tangent finer A regular reg X isOpen_ball xs lx hz
  let B:=fderiv ℝ Z z
  have dx:=surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z (sz.differentiableAt (by simp)).hasFDerivAt
  have u:surfaceCartesianEquiv (B v)∈A.tangentPlane (Z z):=by
    have t:=tan ⟨v,rfl⟩
    change fderiv ℝ X z v∈A.tangentPlane (coordinateToEuclidean (X z)) at t
    rw [show fderiv ℝ X z=surfaceCartesianEquiv.toContinuousLinearMap.comp B from dx.fderiv] at t
    change surfaceCartesianEquiv (B v)∈A.tangentPlane (coordinateToEuclidean (surfaceCartesianEquiv (Z z))) at t
    rwa [surfaceEuclidean_toCartesian] at t
  have est:=tilt _ u
  rw [surfaceEuclidean_toCartesian] at est
  change ‖B v‖≤2*‖P (B v)‖
  linarith [split (B v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_leaf_disk_projected_speed
