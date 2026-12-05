import TwoAxisHelicoid.SectorHarnackChain
noncomputable section
namespace TwoAxisHelicoid
open Complex Metric Set
open scoped Topology ContDiff
/-- Two ordered minimal height functions in logarithmic coordinates, both with Cartesian slope at most one half. -/
structure CMLogSeparationPair (u v : ℂ → ℝ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  lowSmooth : ∀ z ∈ U, ContDiffAt ℝ 2 u z
  highSmooth : ∀ z ∈ U, ContDiffAt ℝ 2 v z
  lowMinimal : ∀ z ∈ U, SublinearSepLogMinimal u z
  highMinimal : ∀ z ∈ U, SublinearSepLogMinimal v z
  lowSlope : ∀ z ∈ U, fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ Real.exp (2*z.re)/4
  highSlope : ∀ z ∈ U, fderiv ℝ v z 1 ^ 2 + fderiv ℝ v z I ^ 2 ≤ Real.exp (2*z.re)/4
  ordered : ∀ z ∈ U, u z < v z
/-- Finite-aspect-ratio boxes give one separation constant for the entire height of their center line, independent of the physical radius and the box size. -/
theorem the_minimal_graph_equation_on_a_logarithmic_rectangle_controls_separation_uniformly_up_to_a_single_angular_collar
    {u v : ℂ → ℝ} {U : Set ℂ} (pair : CMLogSeparationPair u v U)
    {L b r : ℝ} (rp : 0 < r) {m : ℕ} (aspect : 2*b < m*r)
    (box : ∀ z:ℂ, |z.re-L| ≤ r → |z.im| ≤ b → z ∈ U)
    {θ : ℝ} (angle : |θ| ≤ b-r) :
    v ⟨L,θ⟩ - u ⟨L,θ⟩ ≤ minimalGraphSeparationHarnackConstant^m * (v ⟨L,0⟩ - u ⟨L,0⟩) := by
  let S : Set ℂ := {z | z.re=L ∧ |z.im| ≤ b-r}
  have nonneg : 0 ≤ b-r := (abs_nonneg θ).trans angle
  have cv : Convex ℝ S := by
    intro x hx y hy s t hs ht hst
    change x.re=L ∧ |x.im|≤b-r at hx
    change y.re=L ∧ |y.im|≤b-r at hy
    change (s • x+t • y).re=L ∧ |(s • x+t • y).im|≤b-r
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul, hx.1,hy.1]
    refine ⟨by linear_combination L*hst,?_⟩
    calc
      _ ≤ |s*x.im| + |t*y.im| := abs_add_le _ _
      _ ≤ s*(b-r)+t*(b-r) := by rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]; exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hs) (mul_le_mul_of_nonneg_left hy.2 ht)
      _ = _ := by linear_combination (b-r)*hst
  have win : ∀p∈S,closedBall p r ⊆ U := by
    intro p hp z hz
    change p.re=L ∧ |p.im|≤b-r at hp
    have h : ‖z-p‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hz
    apply box
    · simpa only [Complex.sub_re,hp.1] using (Complex.abs_re_le_norm (z-p)).trans h
    · have sep : |z.im-p.im| ≤ r := (Complex.abs_im_le_norm (z-p)).trans h
      have tri := abs_add_le (z.im-p.im) p.im
      rw [sub_add_cancel] at tri
      linarith only [sep,tri,hp.2]
  have zS : (⟨L,θ⟩:ℂ)∈S := ⟨rfl,angle⟩
  have wS : (⟨L,0⟩:ℂ)∈S := ⟨rfl,by simpa using nonneg⟩
  have len : ‖(⟨L,0⟩:ℂ)-⟨L,θ⟩‖ = |θ| := by
    rw [show (⟨L,0⟩:ℂ)-⟨L,θ⟩= -(θ:ℂ)*I by apply Complex.ext <;> simp, norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  exact sector_harnack_log_segment pair.isOpen pair.lowSmooth pair.highSmooth pair.lowMinimal pair.highMinimal pair.lowSlope pair.highSlope cv rp win (fun p hp z hz => pair.ordered z (win p hp (ball_subset_closedBall hz))) zS wS (by rw [len];linarith)
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_minimal_graph_equation_on_a_logarithmic_rectangle_controls_separation_uniformly_up_to_a_single_angular_collar
