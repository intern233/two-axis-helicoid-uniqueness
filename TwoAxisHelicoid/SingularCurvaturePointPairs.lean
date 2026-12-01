import TwoAxisHelicoid.EmbeddedCurvaturePointPicking
import TwoAxisHelicoid.CurvatureSingularSetSubsequence
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric

/-- Every singular neighborhood contains controlled curvature pairs,
with any prescribed CM normalization and arbitrarily small physical
radius. Properness and continuous actual curvature furnish the point
selection; no controlled-pair assumption is added. -/
theorem singular_eventually_controlled_curvature_pairs {E M J : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [TopologicalSpace M]
    {l : Filter J} (X : J → M → E) (κ : J → M → ℝ)
    (embedding : ∀ n, IsClosedEmbedding (X n)) (continuous : ∀ n, Continuous (κ n))
    {x : E}
    (singular : ∀ V∈𝓝 x, ∀ K : ℝ, ∀ᶠ n in l,
      ∃ p : M, X n p∈V ∧ K<κ n p)
    {C ρ : ℝ} (Cp : 0<C) (ρp : 0<ρ) :
    ∀ᶠ n in l, ∃ (p : M) (r : ℝ),
      0<r ∧ r≤ρ/4 ∧ dist (X n p) x<ρ ∧
      2*κ n p^2=C^2/r^2 ∧
      ∀ q : M, dist (X n q) (X n p)≤r → κ n q≤2*κ n p := by
  let R := ρ/4
  have Rp : 0<R := by dsimp [R]; positivity
  have threshold : 0<C/R := div_pos Cp Rp
  filter_upwards [singular (ball x (ρ/2)) (ball_mem_nhds x (half_pos ρp)) (C/R)] with n hn
  obtain ⟨q,near,large⟩ := hn
  obtain ⟨p,t,tp,tR,distpq,_,scale,κp,control⟩ :=
    closed_embedding_linear_point_selection (embedding n) (continuous n) q Rp (threshold.trans large)
  have product : C<t*κ n p := by
    have high : C<R*κ n q := by
      have h := (div_lt_iff₀ Rp).mp large
      nlinarith
    exact high.trans_le scale
  have rootpos : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have rootsq : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have rootone : 1≤Real.sqrt 2 := by nlinarith
  let r := C/(Real.sqrt 2*κ n p)
  have rp : 0<r := div_pos Cp (mul_pos rootpos κp)
  have rt : r≤t := by
    apply (div_le_iff₀ (mul_pos rootpos κp)).mpr
    have mono := mul_le_mul_of_nonneg_right rootone (mul_nonneg tp.le κp.le)
    nlinarith
  have close : dist (X n p) x<ρ := by
    have tri := dist_triangle (X n p) (X n q) x
    have nq : dist (X n q) x<ρ/2 := near
    dsimp [R] at distpq
    linarith
  refine ⟨p,r,rp,rt.trans tR,close,?_,fun w hw => control w (hw.trans rt)⟩
  change 2*κ n p^2=C^2/(C/(Real.sqrt 2*κ n p))^2
  field_simp [Cp.ne',rootpos.ne',κp.ne']
  nlinarith only [rootsq]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.singular_eventually_controlled_curvature_pairs
