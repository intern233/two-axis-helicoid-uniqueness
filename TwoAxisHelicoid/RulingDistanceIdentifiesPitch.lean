module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section
namespace TwoAxisHelicoid
open Set Filter Topology Metric

/-- A horizontal ruling at height z with independent angular speed and phase. -/
noncomputable def cartesianHelicoidRuling (α δ : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1*Real.cos (α*p.2+δ), p.1*Real.sin (α*p.2+δ), p.2]

/-- Distances measured only on one ray of each horizontal ruling determine
the signed angular speed and the phase modulo π. The reference planes of
zero angular speed are included. -/
theorem pitch_and_phase_of_ruling_distances {α β δ ε : ℝ}
    (measured : ∀ z : ℝ, Tendsto (fun n : ℕ =>
      infDist (cartesianHelicoidRuling α δ ((n:ℝ)+1,z)) (range (cartesianHelicoidRuling β ε)))
        atTop (𝓝 0)) :
    α=β ∧ Real.sin (δ-ε)=0 := by
  classical
  have angles (z : ℝ) : Real.sin ((β*z+ε)-(α*z+δ))=0 := by
    let p (n : ℕ) := cartesianHelicoidRuling α δ ((n:ℝ)+1,z)
    let H := range (cartesianHelicoidRuling β ε)
    have lim : Tendsto (fun n : ℕ => infDist (p n) H) atTop (𝓝 0) := measured z
    have close (n : ℕ) : ∃ y∈H, dist (p n) y < infDist (p n) H+1/((n:ℝ)+1) :=
      (infDist_lt_iff (range_nonempty _)).mp (lt_add_of_pos_right _ (by positivity))
    choose q inH distq using close
    have near : Tendsto (fun n : ℕ => q n-p n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (g:=fun n : ℕ => infDist (p n) H+1/((n:ℝ)+1)) (fun _ => norm_nonneg _)
      · intro n
        rw [←dist_eq_norm,dist_comm]
        exact (distq n).le
      · simpa only [zero_add] using lim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have coord (j : Fin 3) : Tendsto (fun n : ℕ => q n j-p n j) atTop (𝓝 0) :=
      (continuous_apply j).continuousAt.tendsto.comp near
    have height : Tendsto (fun n : ℕ => q n 2) atTop (𝓝 z) := by
      have h := coord 2
      change Tendsto (fun n : ℕ => q n 2-z) atTop (𝓝 0) at h
      simpa only [sub_add_cancel,zero_add] using h.add (tendsto_const_nhds (x:=z))
    have scaled (j : Fin 3) (w : ℝ) (value : ∀ n, p n j=((n:ℝ)+1)*w) :
        Tendsto (fun n : ℕ => q n j/((n:ℝ)+1)) atTop (𝓝 w) := by
      have h := ((coord j).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).add
        (tendsto_const_nhds (x:=w))
      simp only [mul_zero,zero_add] at h
      apply h.congr'
      filter_upwards with n
      change (q n j-p n j)*(1/((n:ℝ)+1))+w=q n j/((n:ℝ)+1)
      rw [value]
      have nz : (n:ℝ)+1≠0 := by positivity
      field_simp [nz]
      ring
    have phase : Tendsto (fun n : ℕ => β*q n 2+ε) atTop (𝓝 (β*z+ε)) :=
      ((tendsto_const_nhds (x:=β)).mul height).add tendsto_const_nhds
    have x := (scaled 0 (Real.cos (α*z+δ)) (fun _ => rfl)).mul
      (Real.continuous_sin.continuousAt.tendsto.comp phase)
    have y := (scaled 1 (Real.sin (α*z+δ)) (fun _ => rfl)).mul
      (Real.continuous_cos.continuousAt.tendsto.comp phase)
    have eq : Real.cos (α*z+δ)*Real.sin (β*z+ε)=Real.sin (α*z+δ)*Real.cos (β*z+ε) := by
      apply tendsto_nhds_unique x (y.congr fun n => ?_)
      obtain ⟨⟨r,h⟩,hv⟩ := inH n
      change q n 1/((n:ℝ)+1)*Real.cos (β*q n 2+ε) = q n 0/((n:ℝ)+1)*Real.sin (β*q n 2+ε)
      rw [←hv]
      change (r*Real.sin (β*h+ε))/((n:ℝ)+1)*Real.cos (β*h+ε) =
        (r*Real.cos (β*h+ε))/((n:ℝ)+1)*Real.sin (β*h+ε)
      ring
    rw [Real.sin_sub]
    linear_combination eq
  constructor
  · by_contra different
    have nz : β-α≠0 := sub_ne_zero.mpr (Ne.symm different)
    let z := (Real.pi/2+δ-ε)/(β-α)
    have angle : (β*z+ε)-(α*z+δ)=Real.pi/2 := by
      calc
        _=(β-α)*z+(ε-δ) := by ring
        _=_ := by
          dsimp only [z]
          field_simp [nz]
          ring
    have h := angles z
    rw [angle,Real.sin_pi_div_two] at h
    exact one_ne_zero h
  · have h : Real.sin (ε-δ)=0 := by simpa only [mul_zero,zero_add] using angles 0
    rw [←neg_sub ε δ,Real.sin_neg,h,neg_zero]

private theorem ruling_subset_of_same_phase {α δ ε : ℝ} (phase : Real.sin (δ-ε)=0) :
    range (cartesianHelicoidRuling α δ)⊆range (cartesianHelicoidRuling α ε) := by
  rintro _ ⟨⟨r,z⟩,rfl⟩
  refine ⟨(r*Real.cos (δ-ε),z),?_⟩
  have angle : α*z+δ=(α*z+ε)+(δ-ε) := by ring
  ext j
  fin_cases j
  · change (r*Real.cos (δ-ε))*Real.cos (α*z+ε)=r*Real.cos (α*z+δ)
    rw [angle,Real.cos_add (α*z+ε) (δ-ε),phase,mul_zero,sub_zero]
    ring
  · change (r*Real.cos (δ-ε))*Real.sin (α*z+ε)=r*Real.sin (α*z+δ)
    rw [angle,Real.sin_add (α*z+ε) (δ-ε),phase,mul_zero,add_zero]
    ring
  · rfl

/-- Equality of the two complete unparameterized images, including the
degenerate planar case, is equivalent to the measured pitch and phase. -/
theorem cartesian_helicoid_images_eq_iff {α β δ ε : ℝ} :
    range (cartesianHelicoidRuling α δ)=range (cartesianHelicoidRuling β ε) ↔
      α=β ∧ Real.sin (δ-ε)=0 := by
  constructor
  · intro h
    apply pitch_and_phase_of_ruling_distances
    intro z
    have zero (n : ℕ) : infDist (cartesianHelicoidRuling α δ ((n:ℝ)+1,z))
        (range (cartesianHelicoidRuling β ε))=0 :=
      infDist_zero_of_mem (h ▸ mem_range_self ((n:ℝ)+1,z))
    simp only [zero]
    exact tendsto_const_nhds
  · rintro ⟨rfl,h⟩
    exact Subset.antisymm (ruling_subset_of_same_phase h) (ruling_subset_of_same_phase
      (by rw [←neg_sub δ ε,Real.sin_neg,h,neg_zero]))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.pitch_and_phase_of_ruling_distances
#print axioms TwoAxisHelicoid.cartesian_helicoid_images_eq_iff
