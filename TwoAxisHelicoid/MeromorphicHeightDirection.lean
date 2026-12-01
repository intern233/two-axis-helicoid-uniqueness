import TwoAxisHelicoid.MeromorphicReciprocalCombination
import TwoAxisHelicoid.NullGaussLogSymmetry

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology

/-- Among real directional height differentials of an actual null
curve with double-pole height and logarithmic Gauss derivative, only
the vertical direction can be meromorphic at the puncture. This is the
meromorphic-direction claim in the rotation-alignment argument. -/
theorem meromorphic_null_height_direction_vertical {P:ℂ → Fin 3 → ℂ}
    (analytic:∀ᶠ z in 𝓝[≠] (0:ℂ),∀ j,AnalyticAt ℂ (fun w=>P w j) z)
    (null:∀ᶠ z in 𝓝[≠] (0:ℂ),ComplexNull (P z))
    (height:MeromorphicAt (fun z=>P z 2) 0)
    (heightOrder:meromorphicOrderAt (fun z=>P z 2) 0=(-2:ℤ))
    (gaussOrder:meromorphicOrderAt (logDeriv (fun z=>nullGauss (P z))) 0=(-2:ℤ))
    (c:Fin 3 → ℝ)
    (direction:MeromorphicAt (fun z=>∑ j,(c j:ℂ)*P z j) 0) :
    c 0=0 ∧ c 1=0 := by
  let g:=fun z=>nullGauss (P z)
  have hn:∀ᶠ z in 𝓝[≠] (0:ℂ),P z 2≠0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero height).mp (by rw [heightOrder];norm_num)
  have hol:∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℂ g z := by
    filter_upwards [analytic,null,hn] with z ha hz hh
    exact (nullGauss_analyticAt_of_height ha hz hh).differentiableAt
  have nonzero:∀ᶠ z in 𝓝[≠] (0:ℂ),g z≠0 := by
    filter_upwards [null,hn] with z hz hh
    exact nullGauss_ne_zero_of_height hz hh
  let A:ℂ:=((c 0:ℂ)+I*(c 1:ℂ))/2
  let B:ℂ:=(-(c 0:ℂ)+I*(c 1:ℂ))/2
  have mer:MeromorphicAt (fun z=>A/g z+B*g z) 0 := by
    have old:MeromorphicAt (fun z=>(∑ j,(c j:ℂ)*P z j)/P z 2-(c 2:ℂ)) 0 :=
      (direction.div height).sub (MeromorphicAt.const _ _)
    apply old.congr
    filter_upwards [null,hn] with z hz hh
    obtain ⟨first,second⟩:=null_gauss_reconstruct hz hh
    rw [Fin.sum_univ_three,← first,← second]
    dsimp only [A,B,g]
    field_simp
    ring
  have zero:B=0:=by
    by_contra ne
    exact reciprocal_combination_not_meromorphic ne hol nonzero gaussOrder mer
  have re:=congrArg Complex.re zero
  have im:=congrArg Complex.im zero
  simp [B] at re im
  exact ⟨by linarith,by linarith⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.meromorphic_null_height_direction_vertical
