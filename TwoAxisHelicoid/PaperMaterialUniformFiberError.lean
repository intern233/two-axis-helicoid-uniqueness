import TwoAxisHelicoid.PaperMaterialFiberSquareBounds
import TwoAxisHelicoid.PaperMaterialPlaneJetBound

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped Topology ContDiff NormalGraphNorms

theorem material_uniform_scalar_error {M μ a B:ℝ} (big:1≤M) (mp:0≤μ) (small:μ≤1)
    (ab:|a|≤M) (bp:0≤B) (bb:B≤2*M^2) :
    (B*μ)*(2*|a|+B*μ)≤μ*(8*M^4) := by
  have m0:0≤M:=by linarith
  have mm:M≤M^2:=by nlinarith [mul_nonneg m0 (sub_nonneg.mpr big)]
  have bμ:B*μ≤B:=by simpa using mul_le_mul_of_nonneg_left small bp
  have top:2*|a|+B*μ≤4*M^2:=by linarith
  calc
    _ ≤ (2*M^2*μ)*(4*M^2) := mul_le_mul (mul_le_mul_of_nonneg_right bb mp) top
      (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform scalar first-jet bounds on a fixed compact support control
the whole chart trace. The same constant works for every original index,
rank displacement, and choice of finite material window. -/
theorem uniform_material_fiber_square_error {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G:MaterialDiskRoutes ι o Ω) [DecidableEq G.Edge] (D:G.Edge→ℤ) (χ:ι→ℂ→ℝ)
    (φ:ℂ→ℝ) (n:ℕ) (i:ι) (S:Finset ℤ) (wide:∀ s∈integerWordWindow D (Fintype.card G.Edge*n+Fintype.card G.Edge),s∈S)
    (smooth:∀ i,ContDiff ℝ ∞ (χ i)) (sf:ContDiff ℝ ∞ φ) {z:ℂ}
    (pos:∀ i,0≤χ i z) (one:∑ i,χ i z=1) (zero:∀ e:ℂ,∑ i,fderiv ℝ (χ i) z e=0)
    {M:ℝ} (big:1≤M) (hz:|φ z|≤M) (tiny:Real.sqrt (2/((n:ℝ)+1))≤1) :
    let μ:=Real.sqrt (2/((n:ℝ)+1))
    let T:=materialChartTrial G D χ (bufferedMaterialAmplitude n D) φ i
    |(∑ s∈S,(T s z)^2)-(φ z)^2|≤μ*(8*M^4) ∧
    ∀ e:ℂ, |fderiv ℝ φ z e|≤M → (∑ k,|fderiv ℝ (χ k) z e|)≤M →
      |(∑ s∈S,(fderiv ℝ (T s) z e)^2)-(fderiv ℝ φ z e)^2|≤μ*(8*M^4) := by
  intro μ T
  have all:=material_chart_fiber_square_bounds G D χ φ n i S wide smooth sf pos one zero
  have mp : 0≤μ := Real.sqrt_nonneg _
  have m0:0≤M:=zero_le_one.trans big
  have mm:M≤M^2:=by nlinarith [mul_nonneg m0 (sub_nonneg.mpr big)]
  refine ⟨all.1.trans (material_uniform_scalar_error big mp tiny hz (abs_nonneg _) (by linarith)),?_⟩
  intro e db part
  have bp:0≤|fderiv ℝ φ z e|+|φ z| * ∑ k,|fderiv ℝ (χ k) z e|:=by positivity
  have bb:|fderiv ℝ φ z e|+|φ z| * ∑ k,|fderiv ℝ (χ k) z e|≤2*M^2:=by
    have prod:=mul_le_mul hz part (Finset.sum_nonneg fun _ _ => abs_nonneg _) m0
    nlinarith
  exact (all.2 e).trans (material_uniform_scalar_error big mp tiny db bp bb)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_uniform_scalar_error
#print axioms TwoAxisHelicoid.Paper.uniform_material_fiber_square_error
