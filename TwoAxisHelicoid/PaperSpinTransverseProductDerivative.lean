import TwoAxisHelicoid.PaperSpinCompactRegularMotion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff
/-- A map preserving the whole central slice with nonzero normal velocity
has invertible full derivative. No mixed-derivative assumptions are used. -/
theorem spin_product_transverse_derivative {H : ℂ × ℝ→ℂ × ℝ} {x:ℂ} {d:ℝ}
    (h : ContDiffAt ℝ ∞ H (x,0)) (base : ∀ᶠ z in 𝓝 x,H (z,0)=(z,0))
    (vertical : HasDerivAt (fun t:ℝ=>(H (x,t)).2) d 0) (nd:d≠0) :
    ∃ A : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ),HasFDerivAt H (A:(ℂ × ℝ)→L[ℝ](ℂ × ℝ)) (x,0) := by
  let D:=fderiv ℝ H (x,0)
  have dd : HasFDerivAt H D (x,0) := (h.differentiableAt (by simp)).hasFDerivAt
  have h1 := HasFDerivAt.comp (f:=fun z:ℂ=>(z,(0:ℝ))) x dd (hasFDerivAt_prodMk_left (𝕜:=ℝ) x (0:ℝ))
  have h2 := HasFDerivAt.comp (f:=fun t:ℝ=>(x,t)) 0 dd (hasFDerivAt_prodMk_right (𝕜:=ℝ) x (0:ℝ))
  have ebase : (fun z:ℂ=>H (z,0)) =ᶠ[𝓝 x] (fun z=>(z,(0:ℝ))) := base
  have horizontal' := (h1.congr_of_eventuallyEq ebase.symm).unique (hasFDerivAt_prodMk_left x (0:ℝ))
  have horizontal (v:ℂ) : D (v,0)=(v,0) := (congrArg (fun A:ℂ→L[ℝ](ℂ × ℝ)=>A v) horizontal')
  have dtime := (hasFDerivAt_snd.comp 0 h2).hasDerivAt.unique vertical
  have vtime : (D (0,1)).2=d := dtime
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,t⟩ zero
    have decomp : (v,t)=(v,0)+t • ((0,1):ℂ × ℝ) := by ext <;> simp
    have values : (v,0)+t • D (0,1)=0 := by rwa [decomp,map_add,map_smul,horizontal] at zero
    have tv := congrArg Prod.snd values
    change 0+t*(D (0,1)).2=0 at tv
    have tz : t=0 := (mul_eq_zero.mp (by simpa [vtime] using tv : t*d=0)).resolve_right nd
    subst t
    simpa using values
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  exact ⟨A,dd⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_product_transverse_derivative
