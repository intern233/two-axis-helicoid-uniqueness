import TwoAxisHelicoid.PaperSpatialPolePlusRegular
import Mathlib.Tactic.FinCases

open Complex Filter Set
open scoped Topology ComplexConjugate
namespace TwoAxisHelicoid.Paper

/-- Replacing the horizontal coordinates by x+iy, or by its conjugate, retains
injectivity of the three physical coordinates on any chart domain. -/
theorem horizontal_coordinate_injections {Y : ℂ → Fin 3 → ℝ} {s : Set ℂ}
    (hy : InjOn Y s) :
    let F := fun z => (Y z 0 : ℂ) + I * (Y z 1 : ℂ)
    InjOn (fun z => (F z, Y z 2)) s ∧ InjOn (fun z => (conj (F z), Y z 2)) s := by
  let F := fun z => (Y z 0 : ℂ) + I * (Y z 1 : ℂ)
  have one : InjOn (fun z => (F z, Y z 2)) s := by
    intro u hu v hv eq
    have ch : F u = F v := congrArg Prod.fst eq
    have re := congrArg Complex.re ch
    have im := congrArg Complex.im ch
    have h0 : Y u 0 = Y v 0 := by simpa [F] using re
    have h1 : Y u 1 = Y v 1 := by simpa [F] using im
    have h2 : Y u 2 = Y v 2 := congrArg Prod.snd eq
    apply hy hu hv
    funext i
    fin_cases i <;> assumption
  refine ⟨one, ?_⟩
  intro u hu v hv eq
  have xy : conj (F u) = conj (F v) := congrArg Prod.fst eq
  have zz : Y u 2 = Y v 2 := congrArg Prod.snd eq
  apply one hu hv
  apply Prod.ext _ zz
  simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) xy

/-- A genuine embedded chart excludes a multiple meromorphic pole of either
orientation in its horizontal projection. -/
theorem embedded_chart_excludes_horizontal_pole_pair {Y : ℂ → Fin 3 → ℝ} {s : Set ℂ}
    (hs : s ∈ 𝓝[≠] (0 : ℂ)) (hy : InjOn Y s) (hc : ContinuousOn (fun z => Y z 2) s)
    {A B : ℂ → ℂ} {m : ℕ} (hm : 1 < m) (am : MeromorphicAt A 0)
    (ao : meromorphicOrderAt A 0 = (((-(m : ℤ)) : ℤ) : WithTop ℤ))
    (ab : AnalyticAt ℂ B 0) :
    let F := fun z => (Y z 0 : ℂ) + I * (Y z 1 : ℂ)
    ¬ ((F =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => A z + conj (B z))) ∨
      ((fun z => conj (F z)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => A z + conj (B z)))) := by
  let F := fun z => (Y z 0 : ℂ) + I * (Y z 1 : ℂ)
  have cb : ContDiffAt ℝ 1 (fun z => conj (B z)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0
      ((ab.contDiffAt : ContDiffAt ℂ 1 B 0).restrict_scalars ℝ)
  obtain ⟨left,right⟩ := horizontal_coordinate_injections hy
  dsimp only
  rintro (hg | hg)
  · exact not_injOn_spatial_pole_add_regular hm am ao cb hg hs hc left
  · exact not_injOn_spatial_pole_add_regular hm am ao cb hg hs hc right

end TwoAxisHelicoid.Paper
