import TwoAxisHelicoid.ConformalBarrierMaximum

/-!
A strong maximum principle for `C²` subharmonic functions on the parameter
plane (E. Hopf), for the Laplacian in the second-partial form
`planeSecondPartial ψ z 1 + planeSecondPartial ψ z I` of
`TwoAxisHelicoid.ConformalBarrierDisk`.

* `tube_interior_avoid_weak_max`: a function on a compact set `K` that is `C²`
  and strictly subharmonic on an open `O ⊆ K` is bounded on `K` by a bound on
  `K \ O` (second derivative test).
* `tube_interior_avoid_gauss_laplace`: the Hopf comparison function
  `exp(-α‖z-c‖²)` has Laplacian `4α exp(-α‖z-c‖²)(α‖z-c‖²-1)`.
* `tube_interior_avoid_strong_max`: a `C²` function with nonnegative Laplacian
  on a disk which attains its supremum at the centre is constant on the half
  disk. Proof: take a nearest point `x₀` of the maximum set to a lower point
  `w₀`; on the annulus `r/2 ≤ |z-w₀| ≤ r` (`r = |x₀-w₀|`) compare with the
  Hopf barrier `exp(-α|z-w₀|²) - exp(-αr²)`; then `x₀` is a local maximum of
  the perturbed function, whose derivative at `x₀` is the nonzero derivative
  of the barrier (Fermat's rule).
* `tube_interior_avoid_strong_max_eventually`: the germ version at a local
  maximum.

Reuses `planeSecondPartial`, `planeSecondPartial_nonpos_of_isLocalMax`,
`planeSecondPartial_add` and `planeSecondPartial_exp_neg_mul`
(ConformalBarrierDisk, ConformalBarrierMaximum).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Weak maximum principle for strictly subharmonic functions: the maximum
over a compact set is attained off an open subset on which the function is
`C²` with positive Laplacian. -/
theorem tube_interior_avoid_weak_max {K O : Set ℂ} (compact : IsCompact K) (openO : IsOpen O)
    (sub : O⊆K) {w : ℂ → ℝ} (cont : ContinuousOn w K)
    (smooth : ∀ z∈O,ContDiffAt ℝ 2 w z)
    (strict : ∀ z∈O,0< planeSecondPartial w z 1+planeSecondPartial w z Complex.I)
    {m : ℝ} (edge : ∀ z∈K,z∉O → w z≤ m) : ∀ z∈K,w z≤ m := by
  intro z hz
  obtain ⟨p,hp,maximum⟩ := compact.exists_isMaxOn ⟨z,hz⟩ cont
  have le : w z≤ w p := isMaxOn_iff.mp maximum z hz
  by_cases hpO : p∈O
  · have localMax : IsLocalMax w p := by
      filter_upwards [openO.mem_nhds hpO] with y hy using isMaxOn_iff.mp maximum y (sub hy)
    have t₁ := planeSecondPartial_nonpos_of_isLocalMax (smooth p hpO) localMax 1
    have t₂ := planeSecondPartial_nonpos_of_isLocalMax (smooth p hpO) localMax Complex.I
    have := strict p hpO
    linarith
  · exact le.trans (edge p hp hpO)

/-- The derivative of the squared distance to a point. -/
theorem tube_interior_avoid_sqdist_hasFDerivAt (c y : ℂ) :
    HasFDerivAt (fun x : ℂ => ‖x-c‖^2)
      (2•(innerSL ℝ (y-c)).comp (ContinuousLinearMap.id ℝ ℂ)) y :=
  ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c).norm_sq

theorem tube_interior_avoid_sqdist_fderiv (c y e : ℂ) :
    fderiv ℝ (fun x : ℂ => ‖x-c‖^2) y e=2*⟪y-c,e⟫ := by
  rw [(tube_interior_avoid_sqdist_hasFDerivAt c y).fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,nsmul_eq_mul,Nat.cast_ofNat]

/-- The second directional derivative of the squared distance to a point. -/
theorem tube_interior_avoid_sqdist_second (c z e : ℂ) :
    planeSecondPartial (fun x : ℂ => ‖x-c‖^2) z e=2*‖e‖^2 := by
  have line : (fun y => fderiv ℝ (fun x : ℂ => ‖x-c‖^2) y e)=
      fun y => 2*((innerSL ℝ e) (y-c)) := by
    funext y
    rw [tube_interior_avoid_sqdist_fderiv,innerSL_apply_apply,real_inner_comm e (y-c)]
  have hd : HasFDerivAt (fun y => 2*((innerSL ℝ e) (y-c)))
      ((2:ℝ)•(innerSL ℝ e).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    ((innerSL ℝ e).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c)).const_mul 2
  unfold planeSecondPartial
  rw [line,hd.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,smul_eq_mul,real_inner_self_eq_norm_sq]

/-- Second directional derivatives of an affine image `a f + b`. -/
theorem tube_interior_avoid_affine_second {f : ℂ → ℝ} {z : ℂ} (smooth : ContDiffAt ℝ 2 f z)
    (a b : ℝ) (e : ℂ) :
    planeSecondPartial (fun y => a*f y+b) z e=a*planeSecondPartial f z e := by
  have near : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y :=
    (smooth.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have germ : (fun y => fderiv ℝ (fun x => a*f x+b) y e) =ᶠ[𝓝 z]
      fun y => a*fderiv ℝ f y e := by
    filter_upwards [near] with y hy
    rw [((hy.hasFDerivAt.const_mul a).add_const b).fderiv]
    simp only [_root_.smul_apply,smul_eq_mul]
  have partialSmooth : DifferentiableAt ℝ (fun y => fderiv ℝ f y e) z :=
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)
  unfold planeSecondPartial
  rw [germ.fderiv_eq,(partialSmooth.hasFDerivAt.const_mul a).fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]

/-- The Laplacian of the Hopf comparison function `exp(-α‖z-c‖²)`. -/
theorem tube_interior_avoid_gauss_laplace (c z : ℂ) (α : ℝ) :
    planeSecondPartial (fun x : ℂ => Real.exp (-α*‖x-c‖^2)) z 1+
      planeSecondPartial (fun x : ℂ => Real.exp (-α*‖x-c‖^2)) z Complex.I=
      4*α*Real.exp (-α*‖z-c‖^2)*(α*‖z-c‖^2-1) := by
  have smooth : ContDiffAt ℝ 2 (fun x : ℂ => ‖x-c‖^2) z :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [planeSecondPartial_exp_neg_mul smooth α 1,planeSecondPartial_exp_neg_mul smooth α Complex.I,
    tube_interior_avoid_sqdist_second,tube_interior_avoid_sqdist_second,
    tube_interior_avoid_sqdist_fderiv,tube_interior_avoid_sqdist_fderiv]
  have hre : ⟪z-c,(1:ℂ)⟫=(z-c).re := by simp [Complex.inner]
  have him : ⟪z-c,Complex.I⟫=(z-c).im := by simp [Complex.inner]; ring
  have hn : ‖z-c‖^2=(z-c).re^2+(z-c).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [hre,him,norm_one,Complex.norm_I,hn]
  ring

/-- The derivative of the Hopf comparison function. -/
theorem tube_interior_avoid_gauss_hasFDerivAt (c y : ℂ) (α : ℝ) :
    HasFDerivAt (fun x : ℂ => Real.exp (-α*‖x-c‖^2))
      (Real.exp (-α*‖y-c‖^2)•((-α)•(2•(innerSL ℝ (y-c)).comp (ContinuousLinearMap.id ℝ ℂ)))) y :=
  ((tube_interior_avoid_sqdist_hasFDerivAt c y).const_mul (-α)).exp

/-- **Strong maximum principle** (Hopf) for `C²` functions with nonnegative
Laplacian: attaining the supremum over a disk at its centre forces the
function to be constant on the half disk. -/
theorem tube_interior_avoid_strong_max {ψ : ℂ → ℝ} {z₁ : ℂ} {ρ M : ℝ}
    (smooth : ∀ z∈ball z₁ ρ,ContDiffAt ℝ 2 ψ z)
    (sub : ∀ z∈ball z₁ ρ,0≤ planeSecondPartial ψ z 1+planeSecondPartial ψ z Complex.I)
    (le : ∀ z∈ball z₁ ρ,ψ z≤ M) (top : ψ z₁=M) : ∀ z∈ball z₁ (ρ/2),ψ z=M := by
  intro w₀ hw₀
  by_contra hne
  rw [mem_ball] at hw₀
  obtain ⟨R₀,hR₀⟩ : ∃ R₀ : ℝ,R₀=dist w₀ z₁ := ⟨_,rfl⟩
  have R₀lt : R₀< ρ/2 := by rw [hR₀]; exact hw₀
  have R₀nn : 0≤ R₀ := by rw [hR₀]; exact dist_nonneg
  -- the closed ball around the lower point stays in the disk
  have KbSub : ∀ z∈closedBall w₀ R₀,z∈ball z₁ ρ := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have := dist_triangle z w₀ z₁
    linarith
  have contK : ContinuousOn ψ (closedBall w₀ R₀) := fun z hz =>
    (smooth z (KbSub z hz)).continuousAt.continuousWithinAt
  -- the nearest point of the maximum set
  have closedF : IsClosed (closedBall w₀ R₀∩ψ ⁻¹' {M}) :=
    contK.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have compactF : IsCompact (closedBall w₀ R₀∩ψ ⁻¹' {M}) :=
    (isCompact_closedBall w₀ R₀).of_isClosed_subset closedF inter_subset_left
  have z₁F : z₁∈closedBall w₀ R₀∩ψ ⁻¹' {M} :=
    ⟨by rw [mem_closedBall,dist_comm]; exact hR₀.ge,top⟩
  obtain ⟨x₀,hx₀F,hmin⟩ := compactF.exists_isMinOn ⟨z₁,z₁F⟩
    ((continuous_id.dist continuous_const : Continuous fun z : ℂ => dist z w₀).continuousOn)
  obtain ⟨r,hr⟩ : ∃ r : ℝ,r=dist x₀ w₀ := ⟨_,rfl⟩
  have x₀top : ψ x₀=M := hx₀F.2
  have rpos : 0< r := by
    rw [hr]
    apply dist_pos.mpr
    intro h
    rw [h] at x₀top
    exact hne x₀top
  have rle : r≤ R₀ := by rw [hr]; exact hx₀F.1
  have below : ∀ z,dist z w₀< r → ψ z< M := by
    intro z hz
    have zK : z∈closedBall w₀ R₀ := by rw [mem_closedBall]; linarith
    rcases (le z (KbSub z zK)).lt_or_eq with h|h
    · exact h
    · have := isMinOn_iff.mp hmin z ⟨zK,h⟩
      simp only [id] at this
      linarith
  -- the inner circle lies strictly below the maximum
  have rhalf : 0< r/2 := half_pos rpos
  have innerSub : ∀ z∈sphere w₀ (r/2),z∈closedBall w₀ R₀ := by
    intro z hz
    rw [mem_sphere] at hz
    rw [mem_closedBall]
    linarith
  obtain ⟨p,hpS,hpmax⟩ := (isCompact_sphere w₀ (r/2)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr rhalf.le) (contK.mono innerSub)
  have plow : ψ p< M := below p (by rw [mem_sphere] at hpS; linarith)
  obtain ⟨η,hη⟩ : ∃ η : ℝ,η=M-ψ p := ⟨_,rfl⟩
  have ηpos : 0< η := by rw [hη]; linarith
  have innerBound : ∀ z∈sphere w₀ (r/2),ψ z≤ M-η := by
    intro z hz
    have := isMaxOn_iff.mp hpmax z hz
    rw [hη]
    linarith
  -- the Hopf barrier
  obtain ⟨α,hα⟩ : ∃ α : ℝ,α=8/r^2 := ⟨_,rfl⟩
  have rne : r≠0 := rpos.ne'
  have αpos : 0< α := by rw [hα]; exact div_pos (by norm_num) (pow_pos rpos 2)
  have αr : α*r^2=8 := by rw [hα]; field_simp
  obtain ⟨c₀,hc₀⟩ : ∃ c₀ : ℝ,c₀=Real.exp (-α*r^2) := ⟨_,rfl⟩
  have c₀pos : 0< c₀ := by rw [hc₀]; exact Real.exp_pos _
  obtain ⟨W,hW⟩ : ∃ W : ℂ → ℝ,W=fun z => ψ z+(η*Real.exp (-α*‖z-w₀‖^2)+(-(M+η*c₀))) :=
    ⟨_,rfl⟩
  have Gsmooth : ContDiff ℝ 2 (fun x : ℂ => Real.exp (-α*‖x-w₀‖^2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have Gle (z : ℂ) : Real.exp (-α*‖z-w₀‖^2)≤1 := by
    have h0 : -α*‖z-w₀‖^2≤0 := by
      have := sq_nonneg ‖z-w₀‖
      nlinarith
    calc Real.exp (-α*‖z-w₀‖^2)≤ Real.exp 0 := Real.exp_le_exp.mpr h0
      _ = 1 := Real.exp_zero
  -- the annulus
  obtain ⟨A,hA⟩ : ∃ A : Set ℂ,A=closedBall w₀ r∩{z | r/2≤ dist z w₀} := ⟨_,rfl⟩
  obtain ⟨O,hO⟩ : ∃ O : Set ℂ,O=ball w₀ r∩{z | r/2< dist z w₀} := ⟨_,rfl⟩
  have compactA : IsCompact A := by
    rw [hA]
    exact (isCompact_closedBall w₀ r).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have openO : IsOpen O := by
    rw [hO]
    exact isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have OA : O⊆A := by
    rw [hO,hA]
    rintro z ⟨h1,h2⟩
    exact ⟨ball_subset_closedBall h1,(le_of_lt (show r/2< dist z w₀ from h2) : r/2≤ dist z w₀)⟩
  have AK : ∀ z∈A,z∈closedBall w₀ R₀ := by
    intro z hz
    rw [hA] at hz
    have := hz.1
    rw [mem_closedBall] at this ⊢
    linarith
  have contW : ContinuousOn W A := by
    rw [hW]
    exact (contK.mono AK).add ((continuous_const.mul Gsmooth.continuous).add
      continuous_const).continuousOn
  have smoothW : ∀ z∈O,ContDiffAt ℝ 2 W z := by
    intro z hz
    rw [hW]
    exact (smooth z (KbSub z (AK z (OA hz)))).add
      ((contDiffAt_const.mul Gsmooth.contDiffAt).add contDiffAt_const)
  have strictW : ∀ z∈O,0< planeSecondPartial W z 1+planeSecondPartial W z Complex.I := by
    intro z hz
    have hψ := smooth z (KbSub z (AK z (OA hz)))
    have hH : ContDiffAt ℝ 2 (fun y => η*Real.exp (-α*‖y-w₀‖^2)+(-(M+η*c₀))) z :=
      (contDiffAt_const.mul Gsmooth.contDiffAt).add contDiffAt_const
    have splitW (e : ℂ) : planeSecondPartial W z e=planeSecondPartial ψ z e+
        η*planeSecondPartial (fun x : ℂ => Real.exp (-α*‖x-w₀‖^2)) z e := by
      rw [hW,planeSecondPartial_add hψ hH e,
        tube_interior_avoid_affine_second Gsmooth.contDiffAt η (-(M+η*c₀)) e]
    rw [splitW,splitW]
    have gauss := tube_interior_avoid_gauss_laplace w₀ z α
    have far : r/2< ‖z-w₀‖ := by
      rw [hO] at hz
      have := hz.2
      simp only [mem_ofPred_eq,dist_eq_norm] at this
      exact this
    have farSq : 2< α*‖z-w₀‖^2 := by
      have h1 : (r/2)^2< ‖z-w₀‖^2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left h1 αpos,αr]
    have positive : 0<4*α*Real.exp (-α*‖z-w₀‖^2)*(α*‖z-w₀‖^2-1) := by
      have e1 := Real.exp_pos (-α*‖z-w₀‖^2)
      have h2 : 0< α*‖z-w₀‖^2-1 := by linarith
      exact mul_pos (mul_pos (mul_pos (by norm_num) αpos) e1) h2
    have subz := sub z (KbSub z (AK z (OA hz)))
    have key : η*planeSecondPartial (fun x : ℂ => Real.exp (-α*‖x-w₀‖^2)) z 1+
        η*planeSecondPartial (fun x : ℂ => Real.exp (-α*‖x-w₀‖^2)) z Complex.I=
        η*(4*α*Real.exp (-α*‖z-w₀‖^2)*(α*‖z-w₀‖^2-1)) := by
      rw [← gauss]
      ring
    linarith [mul_pos ηpos positive]
  have edgeW : ∀ z∈A,z∉O → W z≤0 := by
    intro z hz hzO
    have zK := AK z hz
    rw [hA] at hz
    obtain ⟨hz1,hz2⟩ := hz
    rw [mem_closedBall] at hz1
    simp only [mem_ofPred_eq] at hz2
    by_cases hzr : dist z w₀=r
    · have value : Real.exp (-α*‖z-w₀‖^2)=c₀ := by rw [hc₀,← dist_eq_norm,hzr]
      have := le z (KbSub z zK)
      rw [hW]
      simp only
      rw [value]
      linarith
    · have lt : dist z w₀< r := lt_of_le_of_ne hz1 hzr
      have eqHalf : dist z w₀=r/2 := by
        by_contra hh
        apply hzO
        rw [hO]
        exact ⟨by rw [mem_ball]; exact lt,lt_of_le_of_ne hz2 (Ne.symm hh)⟩
      have bound := innerBound z (by rw [mem_sphere]; exact eqHalf)
      have g1 := Gle z
      rw [hW]
      simp only
      nlinarith [mul_le_mul_of_nonneg_left g1 ηpos.le,mul_pos ηpos c₀pos]
  have weak := tube_interior_avoid_weak_max compactA openO OA contW smoothW strictW edgeW
  -- `x₀` is a local maximum of `W`
  have x₀ball : x₀∈ball z₁ ρ := KbSub x₀ hx₀F.1
  have Wx₀ : W x₀=0 := by
    have value : Real.exp (-α*‖x₀-w₀‖^2)=c₀ := by rw [hc₀,← dist_eq_norm,← hr]
    rw [hW]
    simp only
    rw [value,x₀top]
    ring
  have localW : IsLocalMax W x₀ := by
    filter_upwards [ball_mem_nhds x₀ rhalf,isOpen_ball.mem_nhds x₀ball] with z hz1 hz2
    rw [Wx₀]
    rw [mem_ball] at hz1
    by_cases hzr : dist z w₀≤ r
    · apply weak z
      rw [hA]
      refine ⟨by rw [mem_closedBall]; exact hzr,?_⟩
      simp only [mem_ofPred_eq]
      have := dist_triangle x₀ z w₀
      rw [dist_comm x₀ z] at this
      linarith
    · push Not at hzr
      have smaller : Real.exp (-α*‖z-w₀‖^2)< c₀ := by
        rw [hc₀,Real.exp_lt_exp,← dist_eq_norm]
        have : r^2< dist z w₀^2 := by nlinarith
        nlinarith [mul_lt_mul_of_pos_left this αpos]
      have := le z hz2
      rw [hW]
      simp only
      nlinarith [mul_lt_mul_of_pos_left smaller ηpos]
  -- Fermat's rule at `x₀`
  have localψ : IsLocalMax ψ x₀ := by
    filter_upwards [isOpen_ball.mem_nhds x₀ball] with z hz
    rw [x₀top]
    exact le z hz
  have zeroψ := localψ.fderiv_eq_zero
  have zeroW := localW.fderiv_eq_zero
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ x₀) x₀ :=
    ((smooth x₀ x₀ball).differentiableAt (by norm_num)).hasFDerivAt
  have hWd : HasFDerivAt W (fderiv ℝ ψ x₀+
      (η•(Real.exp (-α*‖x₀-w₀‖^2)•((-α)•(2•(innerSL ℝ (x₀-w₀)).comp
        (ContinuousLinearMap.id ℝ ℂ)))))) x₀ := by
    rw [hW]
    exact hψd.add (((tube_interior_avoid_gauss_hasFDerivAt w₀ x₀ α).const_mul η).add_const _)
  have total := hWd.fderiv.symm.trans zeroW
  rw [zeroψ,zero_add] at total
  have applied := congrArg (fun L : ℂ →L[ℝ] ℝ => L (x₀-w₀)) total
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,zero_apply,
    real_inner_self_eq_norm_sq] at applied
  have nr : ‖x₀-w₀‖=r := by rw [hr,dist_eq_norm]
  rw [nr] at applied
  have e0 := Real.exp_pos (-α*r^2)
  have r2 : 0< r^2 := pow_pos rpos 2
  have prod : 0< η*(Real.exp (-α*r^2)*(α*(2*r^2))) :=
    mul_pos ηpos (mul_pos e0 (mul_pos αpos (mul_pos two_pos r2)))
  nlinarith

/-- Germ form of the strong maximum principle: a local maximum of a `C²`
function with nonnegative Laplacian near the point is a local plateau. -/
theorem tube_interior_avoid_strong_max_eventually {ψ : ℂ → ℝ} {z₁ : ℂ}
    (smooth : ∀ᶠ z in 𝓝 z₁,ContDiffAt ℝ 2 ψ z)
    (sub : ∀ᶠ z in 𝓝 z₁,0≤ planeSecondPartial ψ z 1+planeSecondPartial ψ z Complex.I)
    (maximum : IsLocalMax ψ z₁) : ∀ᶠ z in 𝓝 z₁,ψ z=ψ z₁ := by
  obtain ⟨ρ,ρpos,hρ⟩ := Metric.eventually_nhds_iff_ball.mp ((smooth.and sub).and maximum)
  have plateau := tube_interior_avoid_strong_max (fun z hz => (hρ z hz).1.1)
    (fun z hz => (hρ z hz).1.2) (fun z hz => (hρ z hz).2) rfl
  filter_upwards [ball_mem_nhds z₁ (half_pos ρpos)] with z hz using plateau z hz

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_interior_avoid_weak_max
#print axioms TwoAxisHelicoid.tube_interior_avoid_gauss_laplace
#print axioms TwoAxisHelicoid.tube_interior_avoid_strong_max
#print axioms TwoAxisHelicoid.tube_interior_avoid_strong_max_eventually
