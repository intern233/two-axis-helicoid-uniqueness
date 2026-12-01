import TwoAxisHelicoid.PlanarNestedCutoffs

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set MeasureTheory Function Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

/-- Averaging nested square cutoffs divides their common Dirichlet
energy by the number of disjoint transition annuli. -/
noncomputable def planarAveragedCutoff (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, (1/(n:ℝ))*planarSquareCutoff ((4:ℝ)^i.1) p

theorem planarAveragedCutoff_regular (n : ℕ) :
    ContDiff ℝ ∞ (planarAveragedCutoff n) ∧ HasCompactSupport (planarAveragedCutoff n) := by
  have regular (i : Fin n) := planarSquareCutoff_regular (by positivity : 0<(4:ℝ)^i.1)
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (regular i).1),?_⟩
  have each (i : Fin n) :
      HasCompactSupport (fun p => (1/(n:ℝ))*planarSquareCutoff ((4:ℝ)^i.1) p) :=
    (regular i).2.comp_left (g := fun x : ℝ => (1/(n:ℝ))*x) (mul_zero _)
  change HasCompactSupport (fun p => ∑ i : Fin n, (1/(n:ℝ))*planarSquareCutoff ((4:ℝ)^i.1) p)
  convert (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => each i)) using 1
  funext p
  simp only [Finset.sum_apply]

theorem planarAveragedCutoff_bounds {n : ℕ} (positive : 0<n) (p : ℝ × ℝ) :
    0≤planarAveragedCutoff n p ∧ planarAveragedCutoff n p≤1 := by
  have np : 0<(n:ℝ) := by exact_mod_cast positive
  change 0≤(∑ i : Fin n, (1/(n:ℝ))*planarSquareCutoff ((4:ℝ)^i.1) p) ∧
    (∑ i : Fin n, (1/(n:ℝ))*planarSquareCutoff ((4:ℝ)^i.1) p)≤1
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity)
    (planarSquareCutoff_bounds _ p).1),?_⟩
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (planarSquareCutoff_bounds ((4:ℝ)^(i:Fin n).1) p).2
      (show 0≤1/(n:ℝ) by positivity))
  simpa only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div_cancel np.ne'] using upper

theorem planarAveragedCutoff_one {n : ℕ} (positive : 0<n) {p : ℝ × ℝ}
    (small : ‖p‖≤1) : planarAveragedCutoff n p=1 := by
  have np : (n:ℝ)≠0 := by exact_mod_cast positive.ne'
  have one (i : Fin n) : planarSquareCutoff ((4:ℝ)^i.1) p=1 :=
    planarSquareCutoff_one (by positivity) (small.trans (one_le_pow₀ (by norm_num)))
  simp only [planarAveragedCutoff,one,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel np]

theorem planarAveragedCutoff_energy {n : ℕ} (positive : 0<n) :
    planarQuadraticEnergy (fun _ => 0) (planarAveragedCutoff n)=
      (2*lineDirichletEnergy (default : ContDiffBump (0:ℝ))*
        lineMass (default : ContDiffBump (0:ℝ)))/(n:ℝ) := by
  have np : (n:ℝ)≠0 := by exact_mod_cast positive.ne'
  have regular (i : Fin n) := planarSquareCutoff_regular (by positivity : 0<(4:ℝ)^i.1)
  unfold planarAveragedCutoff
  rw [planar_dirichlet_orthogonal_sum
    (fun i => (regular i).1) (fun i => (regular i).2) (by
      intro p w i j different
      exact planarSquareCutoff_dyadic_orthogonal p w (fun equal => different (Fin.ext equal)))]
  have energy (i : Fin n) := planarSquareCutoff_energy (by positivity : 0<(4:ℝ)^i.1)
  simp_rw [energy]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- The planar cutoff estimate needed in a stability argument: smooth
compact tests equal to one on a fixed neighborhood can have arbitrarily
small Dirichlet energy. There is no assumed capacity or decay estimate. -/
theorem exists_planar_smooth_cutoff_small_energy {ε : ℝ} (positive : 0<ε) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ p, 0≤v p ∧ v p≤1) ∧ (∀ p, ‖p‖≤1 → v p=1) ∧
      planarQuadraticEnergy (fun _ => 0) v<ε := by
  let K := 2*lineDirichletEnergy (default : ContDiffBump (0:ℝ))*
    lineMass (default : ContDiffBump (0:ℝ))
  obtain ⟨n,large⟩ := exists_nat_gt (max 1 (K/ε))
  have np : 0<(n:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt large)
  have nn : 0<n := by exact_mod_cast np
  refine ⟨planarAveragedCutoff n,(planarAveragedCutoff_regular n).1,
    (planarAveragedCutoff_regular n).2,planarAveragedCutoff_bounds nn,
    fun p hp => planarAveragedCutoff_one nn hp,?_⟩
  rw [planarAveragedCutoff_energy nn]
  apply (div_lt_iff₀ np).mpr
  have small := (div_lt_iff₀ positive).mp ((le_max_right _ _).trans_lt large)
  simpa only [K,mul_comm,mul_left_comm,mul_assoc] using small

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_planar_smooth_cutoff_small_energy
