import TwoAxisHelicoid.PaperUniformRawNormal
import TwoAxisHelicoid.PaperPlaqueNormalAngle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- All actual original sheets in a sufficiently thin local tube of any parametrized limiting sheet intersect the prescribed normal lines transversely. This includes every point obtained while continuing a chosen seed. -/
theorem BlowdownRegularAtlas.transversality_near_normal_parameter
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y:E3} (hy:y∈L \ S) {Z:Type*} [TopologicalSpace Z] (X V:Z→E3) {z:Z} (center:X z=y)
    (cx:ContinuousAt X z) (cv:ContinuousAt V z) (unit:∀ᶠ w in 𝓝 z,‖V w‖=1)
    (signed:
      let v:=euclideanUnitChartNormal (A.patches y hy).position 0
      V z=v ∨ V z= -v) :
    ∃ U∈𝓝 z,∃ η:ℝ,0<η ∧ ∀ᶠ n in (l:Filter ℕ),∀ w∈U,∀ p:s.carrier,∀ t:ℝ,
      |t|<η → a n • coordinateToEuclidean (s.position p)=X w+t • V w →
      1/2≤|⟪V w,N p⟫| := by
  let v:=euclideanUnitChartNormal (A.patches y hy).position 0
  obtain ⟨δ,dp,all⟩:=A.all_physical_normals_near_regular_point hN_unit hN_perp hfiner regular hits outside hy (by norm_num : (0:ℝ)<1/16)
  have small:∀ᶠ w in 𝓝 z,dist (X w) y<δ/2:=by rw [←center];exact cx.preimage_mem_nhds (ball_mem_nhds _ (half_pos dp))
  have vary:∀ᶠ w in 𝓝 z,‖V w-V z‖<1/16:=by
    have h:∀ᶠ w in 𝓝 z,dist (V w) (V z)<1/16:=cv.preimage_mem_nhds (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/16))
    simpa only [dist_eq_norm] using h
  refine ⟨_,small.and (vary.and unit),δ/2,half_pos dp,?_⟩
  filter_upwards [all] with n physical w inU p t thin eq
  have wsrc:dist (X w) y<δ/2 ∧ ‖V w-V z‖<1/16 ∧ ‖V w‖=1:=inU
  have pos:dist (a n • coordinateToEuclidean (s.position p)) y<δ:=by
    rw [eq]
    refine (dist_triangle _ (X w) y).trans_lt ?_
    rw [dist_eq_norm (X w+t • V w) (X w),show X w+t • V w-X w=t • V w by abel,norm_smul,Real.norm_eq_abs,wsrc.2.2,mul_one]
    linarith [wsrc.1]
  have near:coreNormalDistance (N p) v<1/16:=physical p pos
  rcases signed with plus|minus
  · have h:=wsrc.2.1
    change V z=v at plus
    rw [plus] at h
    exact (plaque_directed_normal_bounds (hN_unit p) near h).1
  · have nv:‖(-V w)-v‖<1/16:=by
      have h:=wsrc.2.1
      change V z= -v at minus
      rw [minus,sub_neg_eq_add] at h
      rwa [show -V w-v= -(V w+v) by abel,norm_neg]
    have scalar:=(plaque_directed_normal_bounds (hN_unit p) near nv).1
    simpa only [inner_neg_left,abs_neg] using scalar

end TwoAxisHelicoid.Paper
