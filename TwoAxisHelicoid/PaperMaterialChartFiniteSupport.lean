import TwoAxisHelicoid.PaperGluedChartRankWeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Finset Metric

theorem integerWordWindow_finite {ι : Type*} [Fintype ι] (D:ι→ℤ) (n:ℕ) :
    (integerWordWindow D n).Finite := by
  classical
  let B : ℤ:=∑ i,|D i|
  have bp : 0≤B := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have each (i:ι): |D i|≤B := Finset.single_le_sum (fun k _=>abs_nonneg (D k)) (Finset.mem_univ i)
  have bound (w:List ι) : |(w.map D).sum|≤(w.length:ℤ)*B:=by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans ((add_le_add (each i) ih).trans_eq (by ring))
  apply (Set.finite_Icc (-((n:ℤ)*B)) ((n:ℤ)*B)).subset
  rintro s ⟨w,len,rfl⟩
  exact abs_le.mp ((bound w).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) bp))

/-- Every sheet label contributing to an interpolated chart weight, even
on the boundary of its support, is in the finite realizable word window. -/
theorem material_chart_weight_off_window {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G:MaterialDiskRoutes ι o Ω) [DecidableEq G.Edge] (D:G.Edge→ℤ) (n:ℕ)
    (χ:ι→ℂ→ℝ) (i:ι) (s:ℤ)
    (off : s∉integerWordWindow D (Fintype.card G.Edge*n+Fintype.card G.Edge)) :
    materialChartWeight G D χ (bufferedMaterialAmplitude n D) i s=0 := by
  classical
  let self:G.Edge:=⟨(i,i),G.center i,mem_ball_self (G.positive i),mem_ball_self (G.positive i)⟩
  funext z
  apply Finset.sum_eq_zero
  intro k _
  suffices bufferedMaterialAmplitude n D (s+G.displacement D i k)=0 by simp [this]
  by_contra active
  by_cases h:(G.disk i ∩ G.disk k).Nonempty
  · rw [G.displacement_eq D i k h] at active
    exact off (buffered_material_amplitude_edge_reachable n D s ⟨(i,k),h⟩ (Or.inr active))
  · have eq:G.displacement D i k=0:=by simp [MaterialDiskRoutes.displacement,h]
    rw [eq,add_zero] at active
    exact off (buffered_material_amplitude_edge_reachable n D s self (Or.inl active))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integerWordWindow_finite
#print axioms TwoAxisHelicoid.Paper.material_chart_weight_off_window
