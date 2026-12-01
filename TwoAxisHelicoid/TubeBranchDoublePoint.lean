import TwoAxisHelicoid.TubeBranchRoot

/-!
Osserman step 2 (first part): double points near a true branch point.

Setting: `X` harmonic and weakly conformal near `z₀`, with branch normal form
`Φ = (z-z₀)^m Ψ` and null leading coefficient `p = Ψ(z₀)`.
* The tangent plane is `span(Re p, Im p)`, with normal `ν = Re p × Im p`
  (`nullFrameNormal`).
* `X(z)` is determined by the tangent projection `π` and the height
  `h = ⟨ν, X - X z₀⟩` (`nullFrame_injective`).
* The height is harmonic. Its complex derivative is `(z-z₀)^m ⟨ν, Ψ⟩`, and
  `⟨ν, Ψ(z₀)⟩ = 0`. If `⟨ν, Ψ⟩ = (z-z₀)^k g` with `g(z₀) ≠ 0`, then
  `h = Re(c (z-z₀)^n) + O(|z-z₀|^{n+1})` with `n = m+k+1` and `c ≠ 0`
  (`branch_height_expansion`, via the power normal form
  `harmonic_power_normal_form`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-- The normal `Re p × Im p` to the tangent plane of a null vector. -/
def nullFrameNormal (p : Fin 3 → ℂ) : Fin 3 → ℝ :=
  ![(p 1).re*(p 2).im-(p 2).re*(p 1).im,(p 2).re*(p 0).im-(p 0).re*(p 2).im,
    (p 0).re*(p 1).im-(p 1).re*(p 0).im]

/-- A vector with zero tangent projection and zero height is zero. -/
theorem nullFrame_injective {p : Fin 3 → ℂ} (hp : ComplexNull p) (hne : p≠0) {x : Fin 3 → ℝ}
    (hπ : nullFrameProjection p x=0) (hν : ∑ j,nullFrameNormal p j*x j=0) : x=0 := by
  obtain ⟨orth,eq⟩ := complexNull_real_imag hp
  have pos := complexNull_real_pos hp hne
  have hden : ((∑ j,(p j).re^2 : ℝ) : ℂ)≠0 := by exact_mod_cast pos.ne'
  rw [nullFrameProjection_apply,div_eq_zero_iff,or_iff_left hden] at hπ
  have ha : ∑ j,x j*(p j).re=0 := by
    have := congrArg Complex.re hπ
    simpa using this
  have hb : ∑ j,x j*(p j).im=0 := by
    have := congrArg Complex.im hπ
    simpa using this
  simp only [Fin.sum_univ_three] at ha hb orth eq pos
  simp only [nullFrameNormal,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at hν
  set a0 := (p 0).re
  set a1 := (p 1).re
  set a2 := (p 2).re
  set b0 := (p 0).im
  set b1 := (p 1).im
  set b2 := (p 2).im
  set n0 := a1*b2-a2*b1 with hn0
  set n1 := a2*b0-a0*b2 with hn1
  set n2 := a0*b1-a1*b0 with hn2
  have lagrange : n0^2+n1^2+n2^2=(a0^2+a1^2+a2^2)*(b0^2+b1^2+b2^2)-(a0*b0+a1*b1+a2*b2)^2 := by
    rw [hn0,hn1,hn2]
    ring
  have Dpos : 0<n0^2+n1^2+n2^2 := by
    rw [lagrange,orth,← eq]
    nlinarith [pos]
  have c0 : (n0^2+n1^2+n2^2)*x 0=0 := by
    linear_combination (b1*n2-b2*n1)*ha+(n1*a2-n2*a1)*hb+n0*hν
  have c1 : (n0^2+n1^2+n2^2)*x 1=0 := by
    linear_combination (b2*n0-b0*n2)*ha+(n2*a0-n0*a2)*hb+n1*hν
  have c2 : (n0^2+n1^2+n2^2)*x 2=0 := by
    linear_combination (b0*n1-b1*n0)*ha+(n0*a1-n1*a0)*hb+n2*hν
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp c0).resolve_left Dpos.ne'
  · exact (mul_eq_zero.mp c1).resolve_left Dpos.ne'
  · exact (mul_eq_zero.mp c2).resolve_left Dpos.ne'

/-- **Power normal form** of a differentiable map whose complex derivative
vanishes to order `N`: `X = X z₀ + Re((z-z₀)^{N+1} Θ(z₀)/(N+1)) + O(|z-z₀|^{N+2})`.
(The remainder argument of `harmonic_conformal_branch_normal_form`, for general
order and without conformality.) -/
theorem harmonic_power_normal_form {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (diff : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ X z)
    {N : ℕ} {Θ : ℂ → Fin 3 → ℂ} (anΘ : AnalyticAt ℂ Θ z₀)
    (fac : ∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^N•Θ z) :
    ∃ C : ℝ,∀ᶠ z in 𝓝 z₀,
      ‖X z-X z₀-coordinateRealPart ((z-z₀)^(N+1)•(((N:ℂ)+1)⁻¹•Θ z₀))‖≤C*‖z-z₀‖^(N+2) := by
  obtain ⟨L,hL⟩ := anΘ.differentiableAt.hasFDerivAt.isBigO_sub.bound
  have hL' : ∀ᶠ z in 𝓝 z₀,‖Θ z-Θ z₀‖≤max L 0*‖z-z₀‖ :=
    hL.mono fun z h => h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨δ,δpos,hδ⟩ := Metric.eventually_nhds_iff.mp (diff.and (fac.and hL'))
  refine ⟨max L 0,?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ δpos] with z hz
  let a : Fin 3 → ℂ := ((N:ℂ)+1)⁻¹•Θ z₀
  let h : ℂ → Fin 3 → ℝ := fun ζ => X ζ-X z₀-coordinateRealPart ((ζ-z₀)^(N+1)•a)
  have deriv_h : ∀ ζ∈ball z₀ δ,HasFDerivAt h
      (nullRealDerivative (immersionComplexCoefficient X ζ)-
        nullRealDerivative ((((N+1:ℕ):ℂ)*(ζ-z₀)^(N+1-1)*1)•a)) ζ := by
    intro ζ hζ
    have dX := (hδ hζ).1
    have hX := immersionComplexCoefficient_hasFDerivAt dX
    have hP : HasDerivAt (fun w => (w-z₀)^(N+1)•a) ((((N+1:ℕ):ℂ)*(ζ-z₀)^(N+1-1)*1)•a) ζ :=
      (((hasDerivAt_id ζ).sub_const z₀).pow (N+1)).smul_const a
    exact (hX.sub_const (X z₀)).sub (realPart_primitive_hasFDerivAt hP)
  have bound : ∀ ζ∈closedBall z₀ ‖z-z₀‖,
      ‖nullRealDerivative (immersionComplexCoefficient X ζ)-
        nullRealDerivative ((((N+1:ℕ):ℂ)*(ζ-z₀)^(N+1-1)*1)•a)‖≤max L 0*‖z-z₀‖^(N+1) := by
    intro ζ hζ
    have hζ' : ζ∈ball z₀ δ := by
      rw [mem_closedBall,dist_eq_norm] at hζ
      rw [mem_ball,dist_eq_norm]
      exact hζ.trans_lt (by simpa [dist_eq_norm] using hz)
    obtain ⟨_,hf,hl⟩ := hδ hζ'
    have eq : immersionComplexCoefficient X ζ-(((N+1:ℕ):ℂ)*(ζ-z₀)^(N+1-1)*1)•a=
        (ζ-z₀)^N•(Θ ζ-Θ z₀) := by
      rw [hf]
      simp only [a,Nat.add_sub_cancel,mul_one,smul_smul,smul_sub]
      congr 1
      rw [show (((N+1:ℕ):ℂ)*(ζ-z₀)^N*((N:ℂ)+1)⁻¹)=(ζ-z₀)^N by
        push_cast
        field_simp]
    have dist : ‖ζ-z₀‖≤‖z-z₀‖ := by rwa [mem_closedBall,dist_eq_norm] at hζ
    rw [← nullRealDerivative_sub,eq]
    calc ‖nullRealDerivative ((ζ-z₀)^N•(Θ ζ-Θ z₀))‖ ≤ ‖(ζ-z₀)^N•(Θ ζ-Θ z₀)‖ :=
          nullRealDerivative_norm_le _
      _ = ‖ζ-z₀‖^N*‖Θ ζ-Θ z₀‖ := by rw [norm_smul,norm_pow]
      _ ≤ ‖ζ-z₀‖^N*(max L 0*‖ζ-z₀‖) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = max L 0*‖ζ-z₀‖^(N+1) := by ring
      _ ≤ max L 0*‖z-z₀‖^(N+1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) dist _) (le_max_right _ _)
  have mvt := (convex_closedBall z₀ ‖z-z₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := h) (fun ζ hζ => (deriv_h ζ (by
      rw [mem_closedBall,dist_eq_norm] at hζ
      rw [mem_ball,dist_eq_norm]
      exact hζ.trans_lt (by simpa [dist_eq_norm] using hz))).hasFDerivWithinAt)
    bound (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall,dist_eq_norm])
  have h0 : h z₀=0 := by
    show X z₀-X z₀-coordinateRealPart ((z₀-z₀)^(N+1)•a)=0
    simp
  rw [h0,sub_zero] at mvt
  calc ‖X z-X z₀-coordinateRealPart ((z-z₀)^(N+1)•(((N:ℂ)+1)⁻¹•Θ z₀))‖ = ‖h z‖ := rfl
    _ ≤ max L 0*‖z-z₀‖^(N+1)*‖z-z₀‖ := mvt
    _ = max L 0*‖z-z₀‖^(N+2) := by ring

/-- The height of `X` above the tangent plane at `z₀`, measured along `ν`. -/
def branchHeight (X : ℂ → Fin 3 → ℝ) (z₀ : ℂ) (ν : Fin 3 → ℝ) (z : ℂ) : ℝ :=
  ∑ j,ν j*(X z j-X z₀ j)

theorem branchHeight_hasFDerivAt {X : ℂ → Fin 3 → ℝ} {z₀ z : ℂ} (ν : Fin 3 → ℝ)
    (hX : DifferentiableAt ℝ X z) :
    HasFDerivAt (branchHeight X z₀ ν)
      (realCoefficientDerivative (∑ j,(ν j : ℂ)*immersionComplexCoefficient X z j)) z := by
  have hj : ∀ j∈(Finset.univ : Finset (Fin 3)),HasFDerivAt (fun w => ν j*(X w j-X z₀ j))
      (ν j•realCoefficientDerivative (immersionComplexCoefficient X z j)) z := fun j _ =>
    ((scalarComplexCoefficient_hasFDerivAt
      (((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt).comp z hX)).sub_const
      (X z₀ j)).const_mul (ν j)
  show HasFDerivAt (fun w => ∑ j,ν j*(X w j-X z₀ j)) _ z
  have key : realCoefficientDerivative (∑ j,(ν j : ℂ)*immersionComplexCoefficient X z j)=
      ∑ j,ν j•realCoefficientDerivative (immersionComplexCoefficient X z j) := by
    ext w
    simp only [realCoefficientDerivative_apply,FunLike.coe_sum,Finset.sum_apply,
      FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,Complex.re_ofReal_mul]
  rw [key]
  exact HasFDerivAt.fun_sum hj

theorem branchHeight_coefficient {X : ℂ → Fin 3 → ℝ} {z₀ z : ℂ} (ν : Fin 3 → ℝ)
    (hX : DifferentiableAt ℝ X z) :
    scalarComplexCoefficient (branchHeight X z₀ ν) z=
      ∑ j,(ν j : ℂ)*immersionComplexCoefficient X z j := by
  rw [scalarComplexCoefficient,(branchHeight_hasFDerivAt ν hX).fderiv]
  apply Complex.ext <;> simp [realCoefficientDerivative_apply]

/-- **Height expansion.** If `⟨ν, Ψ⟩ = (z-z₀)^k g` near `z₀`, the height is
`Re(c (z-z₀)^{m+k+1}) + O(|z-z₀|^{m+k+2})` with `c = g(z₀)/(m+k+1)`. -/
theorem branch_height_expansion {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z) (ν : Fin 3 → ℝ)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ}
    (fac : ∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z)
    {k : ℕ} {g : ℂ → ℂ} (ang : AnalyticAt ℂ g z₀)
    (facν : ∀ᶠ z in 𝓝 z₀,∑ j,(ν j : ℂ)*Ψ z j=(z-z₀)^k*g z) :
    ∃ C : ℝ,∀ᶠ z in 𝓝 z₀,
      |branchHeight X z₀ ν z-(((((m+k:ℕ):ℂ)+1)⁻¹*g z₀)*(z-z₀)^(m+k+1)).re|≤
        C*‖z-z₀‖^(m+k+1+1) := by
  have diffX : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  let Y : ℂ → Fin 3 → ℝ := fun z _ => branchHeight X z₀ ν z
  have diffY : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ Y z := diffX.mono fun z hz =>
    differentiableAt_pi.mpr fun _ => (branchHeight_hasFDerivAt (z₀ := z₀) ν hz).differentiableAt
  have facY : ∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient Y z=(z-z₀)^(m+k)•(fun _ : Fin 3 => g z) := by
    filter_upwards [diffX,fac,facν] with z hz hf hν
    funext j
    show scalarComplexCoefficient (branchHeight X z₀ ν) z=_
    rw [branchHeight_coefficient ν hz,hf]
    simp only [Pi.smul_apply,smul_eq_mul]
    calc ∑ i,(ν i : ℂ)*((z-z₀)^m*Ψ z i)=(z-z₀)^m*∑ i,(ν i : ℂ)*Ψ z i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (z-z₀)^(m+k)*g z := by rw [hν]; ring
  have anΘ : AnalyticAt ℂ (fun z => fun _ : Fin 3 => g z) z₀ :=
    analyticAt_pi_iff.mpr fun _ => ang
  obtain ⟨C,hC⟩ := harmonic_power_normal_form diffY anΘ facY
  refine ⟨C,?_⟩
  filter_upwards [hC] with z hz
  have h0 : branchHeight X z₀ ν z₀=0 := by simp [branchHeight]
  have comp := (norm_le_pi_norm (Y z-Y z₀-coordinateRealPart ((z-z₀)^(m+k+1)•
    ((((m+k:ℕ):ℂ)+1)⁻¹•(fun _ : Fin 3 => g z₀)))) 0).trans hz
  have e : (Y z-Y z₀-coordinateRealPart ((z-z₀)^(m+k+1)•
      ((((m+k:ℕ):ℂ)+1)⁻¹•(fun _ : Fin 3 => g z₀)))) 0=
      branchHeight X z₀ ν z-(((((m+k:ℕ):ℂ)+1)⁻¹*g z₀)*(z-z₀)^(m+k+1)).re := by
    simp only [Pi.sub_apply,coordinateRealPart_apply,Pi.smul_apply,smul_eq_mul,Y,h0,sub_zero]
    congr 2
    ring
  rw [e,Real.norm_eq_abs] at comp
  simpa [add_assoc] using comp

/-- Mean-value bound for powers. -/
theorem norm_pow_sub_pow_le_of_le {u v : ℂ} {M : ℝ} (hu : ‖u‖≤M) (hv : ‖v‖≤M) (n : ℕ) :
    ‖u^n-v^n‖≤n*M^(n-1)*‖u-v‖ := by
  have M0 : 0≤M := (norm_nonneg u).trans hu
  rw [← geom_sum₂_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖∑ i∈Finset.range n,u^i*v^(n-1-i)‖ ≤ ∑ i∈Finset.range n,‖u^i*v^(n-1-i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i∈Finset.range n,M^(n-1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow,norm_pow]
        have hi' : i≤n-1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
        calc ‖u‖^i*‖v‖^(n-1-i) ≤ M^i*M^(n-1-i) := by gcongr
          _ = M^(n-1) := by rw [← pow_add,Nat.add_sub_cancel' hi']
    _ = n*M^(n-1) := by simp

/-- A continuous inverse of the root coordinate on a small disk. -/
theorem branch_root_inverse {ζ : ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ}
    (approx : ApproximatesLinearOn ζ (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0))
    {ε : ℝ} (ερ : ε<ρ) (hsurj : closedBall 0 (ε/2)⊆ζ '' closedBall z₀ ε) :
    ∃ ψ : ℂ → ℂ,ContinuousOn ψ (closedBall 0 (ε/2)) ∧
      ∀ l∈closedBall (0:ℂ) (ε/2),ψ l∈closedBall z₀ ε ∧ ζ (ψ l)=l := by
  have approx' : ApproximatesLinearOn ζ ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (ball z₀ ρ) (1/2 : ℝ≥0) := by
    rw [ContinuousLinearEquiv.coe_refl]
    exact approx
  have hN : ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊=1 := by
    rw [ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnnorm_id]
  have hc : Subsingleton ℂ ∨ (1/2 : ℝ≥0)<
      ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [hN,inv_one]
    norm_num
  let e := approx'.toOpenPartialHomeomorph ζ (ball z₀ ρ) hc isOpen_ball
  have hsub : closedBall z₀ ε⊆ball z₀ ρ := closedBall_subset_ball ερ
  have htarget : closedBall (0:ℂ) (ε/2)⊆e.target := by
    intro l hl
    obtain ⟨z,hz,rfl⟩ := hsurj hl
    exact e.map_source (hsub hz)
  refine ⟨e.symm,e.continuousOn_symm.mono htarget,fun l hl => ?_⟩
  obtain ⟨z,hz,rfl⟩ := hsurj hl
  have hzs : z∈e.source := hsub hz
  have hl' : e.symm (e z)=z := e.left_inv hzs
  have hez : e z=ζ z := rfl
  rw [← hez,hl']
  exact ⟨hz,rfl⟩

/-- **Double points near a simple true branch point** (Osserman step 2,
pointwise form). Suppose the height has an expansion
`h = Re(c (z-z₀)^n) + O(|z-z₀|^{n+1})` with `c ≠ 0` and `(m+1) ∤ n`. Then `X` is
not injective on any punctured neighbourhood of `z₀`. In the root coordinate, for every
small `t` there are `λ` with `|λ| = t` and `z = ζ⁻¹(λ) ≠ z' = ζ⁻¹(ωλ)` with
`X z = X z'`, where `ω` is a primitive `(m+1)`-st root of unity. The proof uses the
intermediate value theorem for
`D(λ) = h(ζ⁻¹ λ) - h(ζ⁻¹(ωλ)) = Re(c(1-ωⁿ)λⁿ) + O(|λ|^{n+1})` on the circle. -/
theorem branch_double_points {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀≠0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) {C : ℝ}
    (rem : ∀ᶠ z in 𝓝 z₀,
      ‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖≤C*‖z-z₀‖^(m+2))
    {n : ℕ} {c : ℂ} (hc : c≠0) {C₃ : ℝ}
    (height : ∀ᶠ z in 𝓝 z₀,
      |branchHeight X z₀ (nullFrameNormal (Ψ z₀)) z-(c*(z-z₀)^n).re|≤C₃*‖z-z₀‖^(n+1))
    (htrue : ¬(m+1)∣n) :
    ∀ U∈𝓝 z₀,¬InjOn X (U\{z₀}) := by
  intro U hU hinj
  have hn0 : n≠0 := by
    rintro rfl
    exact htrue (dvd_zero _)
  obtain ⟨C₁,C₂,est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  obtain ⟨ρ,ρpos,K,K0,ζ0,hpow,quad,approx,-,surj,-⟩ := branch_root_of_estimates
    (F := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀))
    (D := fun z => ((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
      (nullRealDerivative (immersionComplexCoefficient X z))) est
  set F : ℂ → ℂ := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀) with hF
  set ζ := branchRootCoordinate F z₀ m with hζ
  set ν := nullFrameNormal (Ψ z₀) with hν
  set h := branchHeight X z₀ ν with hh
  have contX : ∀ᶠ z in 𝓝 z₀,ContinuousAt X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).continuousAt
  obtain ⟨r₁,r₁pos,hr₁⟩ := Metric.eventually_nhds_iff.mp (height.and contX)
  obtain ⟨r₂,r₂pos,hr₂⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε,εpos,ερ,εr₁,εr₂⟩ : ∃ ε : ℝ,0<ε ∧ ε<ρ ∧ ε<r₁ ∧ ε<r₂ :=
    ⟨min (ρ/2) (min (r₁/2) (r₂/2)),lt_min (by positivity) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  obtain ⟨ψ,ψcont,hψ⟩ := branch_root_inverse approx ερ (surj ε εpos.le ερ)
  have half : ((1/2 : ℝ≥0) : ℝ)=1/2 := by rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  have hsub : closedBall z₀ ε⊆ball z₀ ρ := closedBall_subset_ball ερ
  -- facts at the preimages
  have pre : ∀ l∈closedBall (0:ℂ) (ε/2),ψ l∈ball z₀ ρ ∧ ψ l∈U ∧ dist (ψ l) z₀<r₁ ∧
      ζ (ψ l)=l ∧ ‖ψ l-z₀‖≤2*‖l‖ ∧ ‖(ψ l-z₀)-l‖≤K*‖ψ l-z₀‖^2 := by
    intro l hl
    obtain ⟨hmem,hζl⟩ := hψ l hl
    have hball : ψ l∈ball z₀ ρ := hsub hmem
    have hd : dist (ψ l) z₀≤ε := hmem
    refine ⟨hball,hr₂ (lt_of_le_of_lt hd εr₂),lt_of_le_of_lt hd εr₁,hζl,?_,?_⟩
    · have ha := approx (ψ l) hball z₀ (mem_ball_self ρpos)
      rw [ζ0,sub_zero,ContinuousLinearMap.id_apply,half,hζl] at ha
      have h2 := norm_sub_norm_le (ψ l-z₀) l
      rw [norm_sub_rev (ψ l-z₀) l] at h2
      linarith
    · have hq := quad (ψ l) hball
      rw [hζl,norm_sub_rev l (ψ l-z₀)] at hq
      exact hq
  -- the height in the root coordinate
  set C₄ := (max C₃ 0+‖c‖*n*K)*2^(n+1) with hC₄
  have C₄0 : 0≤C₄ := by
    have : (0:ℝ)≤max C₃ 0 := le_max_right _ _
    positivity
  have hH : ∀ l∈closedBall (0:ℂ) (ε/2),|h (ψ l)-(c*l^n).re|≤C₄*‖l‖^(n+1) := by
    intro l hl
    obtain ⟨-,-,hr,-,d1,d2⟩ := pre l hl
    have d3 := (hr₁ hr).1
    have hM0 : 0≤2*‖l‖ := by positivity
    have d4 := norm_pow_sub_pow_le_of_le d1 (by linarith [norm_nonneg l] : ‖l‖≤2*‖l‖) n
    have e1 : (c*(ψ l-z₀)^n).re-(c*l^n).re=(c*((ψ l-z₀)^n-l^n)).re := by
      rw [← Complex.sub_re,mul_sub]
    have e2 : |(c*((ψ l-z₀)^n-l^n)).re|≤‖c‖*(n*(2*‖l‖)^(n-1)*(K*(2*‖l‖)^2)) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine d4.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine d2.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d1 2) K0
    have e3 : C₃*‖ψ l-z₀‖^(n+1)≤max C₃ 0*(2*‖l‖)^(n+1) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d1 _) (le_max_right _ _))
    have e4 : (2*‖l‖)^(n-1)*(2*‖l‖)^2=(2*‖l‖)^(n+1) := by
      rw [← pow_add]
      congr 1
      omega
    have key : |h (ψ l)-(c*l^n).re|≤|h (ψ l)-(c*(ψ l-z₀)^n).re|+|(c*((ψ l-z₀)^n-l^n)).re| := by
      rw [← e1]
      calc |h (ψ l)-(c*l^n).re|
          = |(h (ψ l)-(c*(ψ l-z₀)^n).re)+((c*(ψ l-z₀)^n).re-(c*l^n).re)| := by
            congr 1
            ring
        _ ≤ _ := abs_add_le _ _
    have e5 : ‖c‖*(n*(2*‖l‖)^(n-1)*(K*(2*‖l‖)^2))=‖c‖*n*K*((2*‖l‖)^(n-1)*(2*‖l‖)^2) := by ring
    calc |h (ψ l)-(c*l^n).re|
        ≤ C₃*‖ψ l-z₀‖^(n+1)+‖c‖*(n*(2*‖l‖)^(n-1)*(K*(2*‖l‖)^2)) := key.trans (add_le_add d3 e2)
      _ ≤ max C₃ 0*(2*‖l‖)^(n+1)+‖c‖*n*K*(2*‖l‖)^(n+1) := by
          rw [e5,e4]
          linarith
      _ = C₄*‖l‖^(n+1) := by
          rw [hC₄,mul_pow]
          ring
  -- a primitive root of unity
  obtain ⟨ω,hω⟩ : ∃ ω : ℂ,IsPrimitiveRoot ω (m+1) :=
    ⟨_,Complex.isPrimitiveRoot_exp (m+1) (Nat.succ_ne_zero m)⟩
  have ωn : ω^n≠1 := fun h1 => htrue ((hω.pow_eq_one_iff_dvd n).mp h1)
  have ωnorm : ‖ω‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (Nat.succ_ne_zero m)).mp
    (by rw [← norm_pow,hω.pow_eq_one,norm_one])
  have ω1 : ω≠1 := by
    rintro rfl
    exact ωn (one_pow n)
  set c' := c*(1-ω^n) with hc'
  have c'0 : c'≠0 := mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm ωn))
  have c'n : 0<‖c'‖ := norm_pos_iff.mpr c'0
  -- the radius
  set t := min (ε/2) (‖c'‖/(4*C₄+1)) with ht
  have tpos : 0<t := lt_min (by positivity) (by positivity)
  have tε : t≤ε/2 := min_le_left _ _
  have tC : 2*C₄*t<‖c'‖ := by
    have h1 : t≤‖c'‖/(4*C₄+1) := min_le_right _ _
    have h2 : t*(4*C₄+1)≤‖c'‖ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [mul_nonneg C₄0 tpos.le]
  have hb : 2*C₄*t^(n+1)<t^n*‖c'‖ := by
    have htn : 0<t^n := pow_pos tpos n
    calc 2*C₄*t^(n+1)=(2*C₄*t)*t^n := by ring
      _ < ‖c'‖*t^n := mul_lt_mul_of_pos_right tC htn
      _ = t^n*‖c'‖ := by ring
  -- endpoints with opposite signs of the model
  obtain ⟨u₁,hu₁⟩ := IsAlgClosed.exists_pow_nat_eq (starRingEnd ℂ c'/(‖c'‖ : ℂ))
    (Nat.pos_of_ne_zero hn0)
  obtain ⟨u₂,hu₂⟩ := IsAlgClosed.exists_pow_nat_eq (-(starRingEnd ℂ c'/(‖c'‖ : ℂ)))
    (Nat.pos_of_ne_zero hn0)
  have hq : ‖starRingEnd ℂ c'/(‖c'‖ : ℂ)‖=1 := by
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self c'n.ne']
  have u₁n : ‖u₁‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u₁) hn0).mp
    rw [← norm_pow,hu₁]
    exact hq
  have u₂n : ‖u₂‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u₂) hn0).mp
    rw [← norm_pow,hu₂,norm_neg]
    exact hq
  have u₁0 : u₁≠0 := by
    intro h0
    rw [h0,norm_zero] at u₁n
    exact zero_ne_one u₁n
  have u₂0 : u₂≠0 := by
    intro h0
    rw [h0,norm_zero] at u₂n
    exact zero_ne_one u₂n
  have hcc : c'*starRingEnd ℂ c'=(‖c'‖ : ℂ)^2 := Complex.mul_conj' c'
  have hcn : (‖c'‖ : ℂ)≠0 := by exact_mod_cast c'n.ne'
  have val1 : (c'*((t:ℂ)*u₁)^n).re=t^n*‖c'‖ := by
    have e : c'*((t:ℂ)*u₁)^n=((t^n*‖c'‖ : ℝ) : ℂ) := by
      rw [mul_pow,hu₁]
      calc c'*((t:ℂ)^n*(starRingEnd ℂ c'/(‖c'‖ : ℂ)))=(t:ℂ)^n*(c'*starRingEnd ℂ c')/(‖c'‖ : ℂ) := by
            ring
        _ = ((t^n*‖c'‖ : ℝ) : ℂ) := by
            rw [hcc,div_eq_iff hcn]
            push_cast
            ring
    rw [e,Complex.ofReal_re]
  have val2 : (c'*((t:ℂ)*u₂)^n).re=-(t^n*‖c'‖) := by
    have e : c'*((t:ℂ)*u₂)^n=((-(t^n*‖c'‖) : ℝ) : ℂ) := by
      rw [mul_pow,hu₂]
      calc c'*((t:ℂ)^n*(-(starRingEnd ℂ c'/(‖c'‖ : ℂ))))=
            -((t:ℂ)^n*(c'*starRingEnd ℂ c'))/(‖c'‖ : ℂ) := by ring
        _ = ((-(t^n*‖c'‖) : ℝ) : ℂ) := by
            rw [hcc,div_eq_iff hcn]
            push_cast
            ring
    rw [e,Complex.ofReal_re]
  -- a path on the circle of radius `t` joining them
  set L := Complex.log (u₂/u₁) with hL
  have Lre : L.re=0 := by
    rw [hL,Complex.log_re,norm_div,u₁n,u₂n,div_one,Real.log_one]
  set γ : ℝ → ℂ := fun s => (t:ℂ)*u₁*Complex.exp ((s:ℂ)*L) with hγ
  have γcont : Continuous γ := by
    rw [hγ]
    fun_prop
  have γnorm : ∀ s : ℝ,‖γ s‖=t := by
    intro s
    show ‖(t:ℂ)*u₁*Complex.exp ((s:ℂ)*L)‖=t
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg tpos.le,u₁n,Complex.norm_exp,
      Complex.re_ofReal_mul,Lre,mul_zero,Real.exp_zero]
    ring
  have γ0 : γ 0=(t:ℂ)*u₁ := by
    show (t:ℂ)*u₁*Complex.exp (((0:ℝ):ℂ)*L)=(t:ℂ)*u₁
    simp
  have γ1 : γ 1=(t:ℂ)*u₂ := by
    show (t:ℂ)*u₁*Complex.exp (((1:ℝ):ℂ)*L)=(t:ℂ)*u₂
    rw [Complex.ofReal_one,one_mul,hL,Complex.exp_log (div_ne_zero u₂0 u₁0)]
    field_simp
  have γball : ∀ s : ℝ,γ s∈closedBall (0:ℂ) (ε/2) := fun s => by
    rw [mem_closedBall,dist_zero_right,γnorm]
    exact tε
  have ωγball : ∀ s : ℝ,ω*γ s∈closedBall (0:ℂ) (ε/2) := fun s => by
    rw [mem_closedBall,dist_zero_right,norm_mul,ωnorm,one_mul,γnorm]
    exact tε
  -- continuity of the double-point function along the path
  have hcont : ∀ z : ℂ,dist z z₀<r₁ → ContinuousAt h z := by
    intro z hz
    have cX := (hr₁ hz).2
    have cj : ∀ j,ContinuousAt (fun w => X w j) z := fun j =>
      (continuous_apply j).continuousAt.comp cX
    show ContinuousAt (fun w => ∑ j,ν j*(X w j-X z₀ j)) z
    simp only [Fin.sum_univ_three]
    exact ((continuousAt_const.mul ((cj 0).sub continuousAt_const)).add
      (continuousAt_const.mul ((cj 1).sub continuousAt_const))).add
      (continuousAt_const.mul ((cj 2).sub continuousAt_const))
  have fcont : ContinuousOn (fun s => h (ψ (γ s))-h (ψ (ω*γ s))) (Icc 0 1) := by
    intro s _
    have p1 := pre (γ s) (γball s)
    have p2 := pre (ω*γ s) (ωγball s)
    have a1 : ContinuousWithinAt (fun s => ψ (γ s)) (Icc 0 1) s :=
      ContinuousWithinAt.comp (f := γ) (x := s) (ψcont (γ s) (γball s)) γcont.continuousWithinAt
        (fun s' _ => γball s')
    have a2 : ContinuousWithinAt (fun s => ψ (ω*γ s)) (Icc 0 1) s :=
      ContinuousWithinAt.comp (f := fun s => ω*γ s) (x := s) (ψcont (ω*γ s) (ωγball s))
        (continuous_const.mul γcont).continuousWithinAt (fun s' _ => ωγball s')
    have b1 : ContinuousWithinAt (fun s => h (ψ (γ s))) (Icc 0 1) s :=
      ContinuousAt.comp_continuousWithinAt (f := fun s => ψ (γ s)) (x := s) (hcont _ p1.2.2.1) a1
    have b2 : ContinuousWithinAt (fun s => h (ψ (ω*γ s))) (Icc 0 1) s :=
      ContinuousAt.comp_continuousWithinAt (f := fun s => ψ (ω*γ s)) (x := s) (hcont _ p2.2.2.1) a2
    exact b1.sub b2
  -- the model term dominates the error on the circle
  have est_on : ∀ s : ℝ,|(h (ψ (γ s))-h (ψ (ω*γ s)))-(c'*(γ s)^n).re|≤2*C₄*t^(n+1) := by
    intro s
    have e1 := hH (γ s) (γball s)
    have e2 := hH (ω*γ s) (ωγball s)
    rw [γnorm] at e1
    rw [norm_mul,ωnorm,one_mul,γnorm] at e2
    have e3 : (c*(γ s)^n).re-(c*(ω*γ s)^n).re=(c'*(γ s)^n).re := by
      rw [← Complex.sub_re,hc']
      congr 1
      ring
    have a1 := abs_le.mp e1
    have a2 := abs_le.mp e2
    rw [abs_le]
    constructor <;> linarith
  have v0 : (c'*(γ 0)^n).re=t^n*‖c'‖ := by rw [γ0]; exact val1
  have v1 : (c'*(γ 1)^n).re=-(t^n*‖c'‖) := by rw [γ1]; exact val2
  have f0 : 0<h (ψ (γ 0))-h (ψ (ω*γ 0)) := by
    have e := abs_le.mp (est_on 0)
    linarith [e.1]
  have f1 : h (ψ (γ 1))-h (ψ (ω*γ 1))<0 := by
    have e := abs_le.mp (est_on 1)
    linarith [e.2]
  obtain ⟨s,-,fs⟩ := intermediate_value_Icc' zero_le_one fcont ⟨f1.le,f0.le⟩
  -- the double point
  have l0 : γ s≠0 := by
    intro h0
    have := γnorm s
    rw [h0,norm_zero] at this
    exact tpos.ne this
  have p1 := pre (γ s) (γball s)
  have p2 := pre (ω*γ s) (ωγball s)
  have hne : ψ (γ s)≠ψ (ω*γ s) := by
    intro heq
    have h1 : ζ (ψ (γ s))=ζ (ψ (ω*γ s)) := by rw [heq]
    rw [p1.2.2.2.1,p2.2.2.2.1] at h1
    have h2 : (1-ω)*γ s=0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3|h3
    · exact ω1 (sub_eq_zero.mp h3).symm
    · exact l0 h3
  have ω0 : ω≠0 := by
    intro h0
    rw [h0,norm_zero] at ωnorm
    exact zero_ne_one ωnorm
  have nz1 : ψ (γ s)≠z₀ := by
    intro h0
    apply l0
    rw [← p1.2.2.2.1,h0,ζ0]
  have nz2 : ψ (ω*γ s)≠z₀ := by
    intro h0
    apply mul_ne_zero ω0 l0
    rw [← p2.2.2.2.1,h0,ζ0]
  apply hne
  apply hinj ⟨p1.2.1,nz1⟩ ⟨p2.2.1,nz2⟩
  have h1 : ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X (ψ (γ s))-X z₀)=
      ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X (ψ (ω*γ s))-X z₀) := by
    rw [hpow _ p1.1,hpow _ p2.1,p1.2.2.2.1,p2.2.2.2.1,mul_pow ω (γ s) (m+1),hω.pow_eq_one,one_mul]
  have hπ : nullFrameProjection (Ψ z₀) (X (ψ (γ s))-X (ψ (ω*γ s)))=0 := by
    have hm : ((m:ℝ)+1)≠0 := by positivity
    have h2 := (smul_right_inj hm).mp h1
    rw [show X (ψ (γ s))-X (ψ (ω*γ s))=(X (ψ (γ s))-X z₀)-(X (ψ (ω*γ s))-X z₀) by abel,
      map_sub,h2,sub_self]
  have hνeq : ∑ j,nullFrameNormal (Ψ z₀) j*(X (ψ (γ s))-X (ψ (ω*γ s))) j=0 := by
    have h2 : h (ψ (γ s))-h (ψ (ω*γ s))=
        ∑ j,nullFrameNormal (Ψ z₀) j*(X (ψ (γ s))-X (ψ (ω*γ s))) j := by
      simp only [hh,hν,branchHeight,Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← h2]
    exact fs
  exact sub_eq_zero.mp (nullFrame_injective nullΨ Ψ0 hπ hνeq)

/-- **Planar branch points are not locally injective.** If `⟨ν, Ψ⟩` vanishes
identically near `z₀` (the height vanishes, so `X` lies in its tangent plane
near `z₀`) and `m ≥ 1`, then `X` is not injective on any punctured neighbourhood
of `z₀`. The fibres of the tangent projection over `w ≠ 0` have `m+1 ≥ 2` points. -/
theorem branch_planar_not_injective {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀≠0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) {C : ℝ}
    (rem : ∀ᶠ z in 𝓝 z₀,
      ‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖≤C*‖z-z₀‖^(m+2))
    (planar : ∀ᶠ z in 𝓝 z₀,∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j=0) (hm : 0<m) :
    ∀ U∈𝓝 z₀,¬InjOn X (U\{z₀}) := by
  intro U hU hinj
  obtain ⟨C₁,C₂,est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  obtain ⟨ρ,ρpos,-,-,-,-,-,-,-,-,card⟩ := branch_root_of_estimates
    (F := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀))
    (D := fun z => ((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
      (nullRealDerivative (immersionComplexCoefficient X z))) est
  -- the height vanishes near `z₀`
  have diffX : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  obtain ⟨r,rpos,hr⟩ := Metric.eventually_nhds_iff.mp (diffX.and (fac.and planar))
  have hzero : ∀ z∈ball z₀ r,branchHeight X z₀ (nullFrameNormal (Ψ z₀)) z=0 := by
    intro z hz
    have hd : ∀ y∈ball z₀ r,HasFDerivWithinAt (branchHeight X z₀ (nullFrameNormal (Ψ z₀)))
        (0 : ℂ →L[ℝ] ℝ) (ball z₀ r) y := by
      intro y hy
      obtain ⟨dy,fy,py⟩ := hr hy
      have hD := branchHeight_hasFDerivAt (z₀ := z₀) (nullFrameNormal (Ψ z₀)) dy
      have hcoef : ∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*immersionComplexCoefficient X y j=0 := by
        rw [fy]
        simp only [Pi.smul_apply,smul_eq_mul]
        calc ∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*((y-z₀)^m*Ψ y j)=
            (y-z₀)^m*∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ y j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [py,mul_zero]
      have h0 : realCoefficientDerivative 0=0 := by
        ext w
        simp
      rw [hcoef,h0] at hD
      exact hD.hasFDerivWithinAt
    have mvt := (convex_ball z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd
      (fun _ _ => by simp) (mem_ball_self rpos) hz
    have h0 : branchHeight X z₀ (nullFrameNormal (Ψ z₀)) z₀=0 := by simp [branchHeight]
    rw [h0,sub_zero,zero_mul,norm_le_zero_iff] at mvt
    exact mvt
  obtain ⟨r₂,r₂pos,hr₂⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε,εpos,ερ,εr,εr₂⟩ : ∃ ε : ℝ,0<ε ∧ ε<ρ ∧ ε<r ∧ ε<r₂ :=
    ⟨min (ρ/2) (min (r/2) (r₂/2)),lt_min (by positivity) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hpos : (0:ℝ)<(ε/2)^(m+1) := by positivity
  have hw0 : ((((ε/2)^(m+1) : ℝ)) : ℂ)≠0 := by exact_mod_cast hpos.ne'
  have hw : ‖((((ε/2)^(m+1) : ℝ)) : ℂ)‖≤(ε/2)^(m+1) := by
    rw [Complex.norm_real,Real.norm_of_nonneg hpos.le]
  have hcard := card ε εpos.le ερ _ hw0 hw
  have hfin := Set.finite_of_ncard_ne_zero (s := closedBall z₀ ε∩
    (fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀))⁻¹'
      {((((ε/2)^(m+1) : ℝ)) : ℂ)}) (by rw [hcard]; omega)
  obtain ⟨a,b,ha,hb,hab⟩ := (Set.one_lt_ncard_iff hfin).mp (by rw [hcard]; omega)
  obtain ⟨haB,haF⟩ := ha
  obtain ⟨hbB,hbF⟩ := hb
  have inU : ∀ z∈closedBall z₀ ε,z∈U := fun z hz =>
    hr₂ (lt_of_le_of_lt (show dist z z₀≤ε from hz) εr₂)
  have inr : ∀ z∈closedBall z₀ ε,z∈ball z₀ r := fun z hz =>
    lt_of_le_of_lt (show dist z z₀≤ε from hz) εr
  have notz₀ : ∀ z,((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀)=
      ((((ε/2)^(m+1) : ℝ)) : ℂ) → z≠z₀ := by
    intro z hz h0
    rw [h0,sub_self,map_zero,smul_zero] at hz
    exact hw0 hz.symm
  apply hab
  apply hinj ⟨inU a haB,notz₀ a haF⟩ ⟨inU b hbB,notz₀ b hbF⟩
  have h1 : ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X a-X z₀)=
      ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X b-X z₀) :=
    (show _=_ from haF).trans (show _=_ from hbF).symm
  have hm1 : ((m:ℝ)+1)≠0 := by positivity
  have h2 := (smul_right_inj hm1).mp h1
  have hπ : nullFrameProjection (Ψ z₀) (X a-X b)=0 := by
    rw [show X a-X b=(X a-X z₀)-(X b-X z₀) by abel,map_sub,h2,sub_self]
  have hν : ∑ j,nullFrameNormal (Ψ z₀) j*(X a-X b) j=0 := by
    have e : branchHeight X z₀ (nullFrameNormal (Ψ z₀)) a-branchHeight X z₀ (nullFrameNormal (Ψ z₀)) b=
        ∑ j,nullFrameNormal (Ψ z₀) j*(X a-X b) j := by
      simp only [branchHeight,Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← e,hzero a (inr a haB),hzero b (inr b hbB),sub_zero]
  exact sub_eq_zero.mp (nullFrame_injective nullΨ Ψ0 hπ hν)

/-- **Non-injectivity at planar and simple true branch points.** For a weakly
conformal harmonic map with branch normal form `(m, Ψ)` at `z₀`:
* if `m ≥ 1` and `⟨ν, Ψ⟩ ≡ 0` near `z₀` (planar), or
* if `⟨ν, Ψ⟩ = (z-z₀)^k g` with `g(z₀) ≠ 0` and `(m+1) ∤ (m+k+1)`
  (height order not a multiple of the sheet number),
then `X` is not injective on any punctured neighbourhood of `z₀` (the double
points found are regular points `≠ z₀`). -/
theorem harmonic_branch_not_injective {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ᶠ z in 𝓝 z₀,ConformalCoordinateDerivatives X z)
    (nonflat : ¬∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=0) :
    ∃ (m : ℕ) (Ψ : ℂ → Fin 3 → ℂ),AnalyticAt ℂ Ψ z₀ ∧ Ψ z₀≠0 ∧ ComplexNull (Ψ z₀) ∧
      (∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) ∧
      (0<m → (∀ᶠ z in 𝓝 z₀,∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j=0) →
        ∀ U∈𝓝 z₀,¬InjOn X (U\{z₀})) ∧
      ∀ (k : ℕ) (g : ℂ → ℂ),AnalyticAt ℂ g z₀ → g z₀≠0 →
        (∀ᶠ z in 𝓝 z₀,∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j=(z-z₀)^k*g z) →
        ¬(m+1)∣(m+k+1) → ∀ U∈𝓝 z₀,¬InjOn X (U\{z₀}) := by
  obtain ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,C,rem⟩ := harmonic_conformal_branch_normal_form harmonic conformal nonflat
  refine ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,fun hm planar =>
    branch_planar_not_injective harmonic anΨ Ψ0 nullΨ fac rem planar hm,?_⟩
  intro k g ang g0 facν htrue
  obtain ⟨C₃,hC₃⟩ := branch_height_expansion harmonic (nullFrameNormal (Ψ z₀)) fac ang facν
  have hc : (((m+k:ℕ):ℂ)+1)⁻¹*g z₀≠0 :=
    mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (m+k))) g0
  exact branch_double_points harmonic anΨ Ψ0 nullΨ fac rem hc hC₃ htrue

/-- **Contrapositive: branch points of an injective map are of false type.**
If a weakly conformal harmonic map is injective on a punctured neighbourhood of a
branch point `z₀` (for instance, injective on the regular locus near an
isolated branch point), then
either `m = 0` (a regular point), or `⟨ν, Ψ⟩` has some finite vanishing order `k`
with `(m+1) ∣ (m+k+1)`: the leading height term is invariant under the deck rotation
of the `m+1` sheets. Only these false-type branch points remain for
Gulliver/Alt or the coincident-sheet argument. -/
theorem harmonic_injective_branch_false_type {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ᶠ z in 𝓝 z₀,ConformalCoordinateDerivatives X z)
    (nonflat : ¬∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=0)
    (injective : ∃ U∈𝓝 z₀,InjOn X (U\{z₀})) :
    ∃ (m : ℕ) (Ψ : ℂ → Fin 3 → ℂ),AnalyticAt ℂ Ψ z₀ ∧ Ψ z₀≠0 ∧ ComplexNull (Ψ z₀) ∧
      (∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) ∧
      (m=0 ∨ ∃ (k : ℕ) (g : ℂ → ℂ),AnalyticAt ℂ g z₀ ∧ g z₀≠0 ∧
        (∀ᶠ z in 𝓝 z₀,∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j=(z-z₀)^k*g z) ∧
        (m+1)∣(m+k+1)) := by
  obtain ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,hplanar,htrue⟩ := harmonic_branch_not_injective harmonic conformal nonflat
  obtain ⟨U,hU,hinj⟩ := injective
  refine ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,?_⟩
  rcases Nat.eq_zero_or_pos m with hm|hm
  · exact Or.inl hm
  right
  have anν : AnalyticAt ℂ (fun z => ∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j) z₀ :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp anΨ j)
  by_cases hz : ∀ᶠ z in 𝓝 z₀,∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j=0
  · exact absurd hinj (hplanar hm hz U hU)
  obtain ⟨k,g,ang,g0,hfac⟩ := anν.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  have hfac' : ∀ᶠ z in 𝓝 z₀,∑ j,(nullFrameNormal (Ψ z₀) j : ℂ)*Ψ z j=(z-z₀)^k*g z :=
    hfac.mono fun z h => by rw [h,smul_eq_mul]
  refine ⟨k,g,ang,g0,hfac',?_⟩
  by_contra hdiv
  exact htrue k g ang g0 hfac' hdiv U hU hinj

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.nullFrame_injective
#print axioms TwoAxisHelicoid.harmonic_power_normal_form
#print axioms TwoAxisHelicoid.branchHeight_coefficient
#print axioms TwoAxisHelicoid.branch_height_expansion
#print axioms TwoAxisHelicoid.norm_pow_sub_pow_le_of_le
#print axioms TwoAxisHelicoid.branch_root_inverse
#print axioms TwoAxisHelicoid.branch_double_points
#print axioms TwoAxisHelicoid.branch_planar_not_injective
#print axioms TwoAxisHelicoid.harmonic_branch_not_injective
#print axioms TwoAxisHelicoid.harmonic_injective_branch_false_type
