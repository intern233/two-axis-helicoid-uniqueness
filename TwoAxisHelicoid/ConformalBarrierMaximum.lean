import TwoAxisHelicoid.ConformalBarrierDisk

/-!
Maximum principle for conformal disks harmonic for the conformally
Euclidean metric `δ⁻² g` (assembly of `TwoAxisHelicoid.ConformalBarrierDisk`).
The perturbed function `exp(-K δ∘u) + ε|z|²` is strictly subharmonic
wherever the disk enters the low part of the collar; the second
derivative test then excludes an interior minimum of `δ∘u` below one.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Additivity of the second directional derivative for `C²` maps. -/
theorem planeSecondPartial_add {f g : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (e : ℂ) :
    planeSecondPartial (fun y => f y+g y) z e=planeSecondPartial f z e+planeSecondPartial g z e := by
  have nearF : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have nearG : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have germ : (fun y => fderiv ℝ (fun x => f x+g x) y e) =ᶠ[𝓝 z]
      fun y => fderiv ℝ f y e+fderiv ℝ g y e := by
    filter_upwards [nearF,nearG] with y h1 h2
    have hsum : HasFDerivAt (fun x => f x+g x) (fderiv ℝ f y+fderiv ℝ g y) y :=
      h1.hasFDerivAt.add h2.hasFDerivAt
    rw [hsum.fderiv]
    rfl
  have df : DifferentiableAt ℝ (fun y => fderiv ℝ f y e) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)
  have dg : DifferentiableAt ℝ (fun y => fderiv ℝ g y e) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)
  unfold planeSecondPartial
  have hsum : HasFDerivAt (fun y => fderiv ℝ f y e+fderiv ℝ g y e)
      (fderiv ℝ (fun y => fderiv ℝ f y e) z+fderiv ℝ (fun y => fderiv ℝ g y e) z) z :=
    df.hasFDerivAt.add dg.hasFDerivAt
  rw [germ.fderiv_eq,hsum.fderiv]
  rfl

/-- The second directional derivative of `ε‖z‖²`. -/
theorem planeSecondPartial_norm_sq (ε : ℝ) (z e : ℂ) :
    planeSecondPartial (fun y : ℂ => ε*‖y‖^2) z e=2*ε*‖e‖^2 := by
  have first (y : ℂ) : fderiv ℝ (fun x : ℂ => ε*‖x‖^2) y e=ε*(2*⟪y,e⟫) := by
    have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul ε).fderiv
    rw [h,_root_.smul_apply,_root_.smul_apply,innerSL_apply_apply,smul_eq_mul,nsmul_eq_mul]
    push_cast
    ring
  have line : (fun y => fderiv ℝ (fun x : ℂ => ε*‖x‖^2) y e)=
      fun y => (ε*2)*((innerSL ℝ).flip e y) := by
    funext y
    rw [first]
    simp only [ContinuousLinearMap.flip_apply,innerSL_apply_apply]
    ring
  unfold planeSecondPartial
  rw [line]
  have hd : HasFDerivAt (fun y => (ε*2)*((innerSL ℝ).flip e y))
      ((ε*2)•(innerSL ℝ).flip e) z :=
    ((innerSL ℝ).flip e).hasFDerivAt.const_mul (ε*2)
  rw [hd.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.flip_apply,innerSL_apply_apply,smul_eq_mul,
    real_inner_self_eq_norm_sq]
  ring

/-- Second directional derivative of `exp(-K g)`. -/
theorem planeSecondPartial_exp_neg_mul {g : ℂ → ℝ} {z : ℂ} (smooth : ContDiffAt ℝ 2 g z)
    (K : ℝ) (e : ℂ) :
    planeSecondPartial (fun y => Real.exp (-K*g y)) z e=
      Real.exp (-K*g z)*(K^2*(fderiv ℝ g z e)^2-K*planeSecondPartial g z e) := by
  have near : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
    (smooth.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have inner (y : ℂ) (hy : DifferentiableAt ℝ g y) :
      HasFDerivAt (fun x => Real.exp (-K*g x))
        (Real.exp (-K*g y)•((-K)•fderiv ℝ g y)) y :=
    (hy.hasFDerivAt.const_mul (-K)).exp
  have germ : (fun y => fderiv ℝ (fun x => Real.exp (-K*g x)) y e) =ᶠ[𝓝 z]
      fun y => Real.exp (-K*g y)*(-K*fderiv ℝ g y e) := by
    filter_upwards [near] with y hy
    rw [(inner y hy).fderiv]
    simp [smul_eq_mul]
  have dz := smooth.differentiableAt (by norm_num)
  have hExp : HasFDerivAt (fun y => Real.exp (-K*g y))
      (Real.exp (-K*g z)•((-K)•fderiv ℝ g z)) z := inner z dz
  have hPart : HasFDerivAt (fun y => -K*fderiv ℝ g y e)
      ((-K)•fderiv ℝ (fun y => fderiv ℝ g y e) z) z :=
    ((((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)).hasFDerivAt).const_mul (-K)
  have product : HasFDerivAt (fun y => Real.exp (-K*g y)*(-K*fderiv ℝ g y e))
      (Real.exp (-K*g z)•((-K)•fderiv ℝ (fun y => fderiv ℝ g y e) z)+
        (-K*fderiv ℝ g z e)•(Real.exp (-K*g z)•((-K)•fderiv ℝ g z))) z :=
    hExp.mul hPart
  unfold planeSecondPartial
  rw [germ.fderiv_eq,product.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Maximum principle for conformal disks harmonic for the metric
`δ⁻² g`: if the boundary circle lies in `{δ = 1}` and the collar
`{0 < δ < 1}` has mean convex level sets, the closed disk lies in
`{δ = 1}`. -/
theorem conformal_barrier_disk_stays_in_core
    {δ : E → ℝ} (smoothδ : ContDiff ℝ 2 δ) (atMostOne : ∀ x,δ x≤1)
    (collar : ∀ x,0<δ x → δ x<1 → fderiv ℝ δ x≠0)
    (meanConvex : ∀ x,0<δ x → δ x<1 → ∀ w₁ w₂ : E,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
      fderiv ℝ δ x w₁=0 → fderiv ℝ δ x w₂=0 →
      fderiv ℝ (fderiv ℝ δ) x w₁ w₁+fderiv ℝ (fderiv ℝ δ) x w₂ w₂≤0)
    {u : ℂ → E} (continuousU : ContinuousOn u (closedBall 0 1))
    (smoothU : ∀ z∈ball (0:ℂ) 1,ContDiffAt ℝ 2 u z)
    (positive : ∀ z∈closedBall (0:ℂ) 1,0<δ (u z))
    (boundary : ∀ z∈sphere (0:ℂ) 1,δ (u z)=1)
    (conformal : ∀ z∈ball (0:ℂ) 1,⟪fderiv ℝ u z 1,fderiv ℝ u z Complex.I⟫=0 ∧
      ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z Complex.I‖)
    (harmonic : ∀ z∈ball (0:ℂ) 1,
      planeSecondPartial u z 1+planeSecondPartial u z Complex.I=
        (2*fderiv ℝ δ (u z) (fderiv ℝ u z 1)/δ (u z))•fderiv ℝ u z 1+
        (2*fderiv ℝ δ (u z) (fderiv ℝ u z Complex.I)/δ (u z))•fderiv ℝ u z Complex.I-
        ((‖fderiv ℝ u z 1‖^2+‖fderiv ℝ u z Complex.I‖^2)/δ (u z))•
          (toDual ℝ E).symm (fderiv ℝ δ (u z))) :
    ∀ z∈closedBall (0:ℂ) 1,δ (u z)=1 := by
  by_contra failure
  push Not at failure
  obtain ⟨z₁,hz₁,ne₁⟩ := failure
  have below₁ : δ (u z₁)<1 := lt_of_le_of_ne (atMostOne _) ne₁
  have compactK : IsCompact (closedBall (0:ℂ) 1) := isCompact_closedBall 0 1
  have continuousG : ContinuousOn (δ ∘ u) (closedBall 0 1) :=
    smoothδ.continuous.comp_continuousOn continuousU
  obtain ⟨z₀,hz₀,minimum⟩ := compactK.exists_isMinOn ⟨z₁,hz₁⟩ continuousG
  have minLe (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : δ (u z₀)≤δ (u z) :=
    isMinOn_iff.mp minimum z hz
  have tpos : 0<δ (u z₀) := positive z₀ hz₀
  have tlt : δ (u z₀)<1 := lt_of_le_of_lt (minLe z₁ hz₁) below₁
  obtain ⟨t,ht⟩ : ∃ t : ℝ,t=δ (u z₀) := ⟨_,rfl⟩
  rw [← ht] at tpos tlt
  obtain ⟨τ,hτ⟩ : ∃ τ : ℝ,τ=(t+1)/2 := ⟨_,rfl⟩
  have tτ : t<τ := by rw [hτ]; linarith
  have τ1 : τ<1 := by rw [hτ]; linarith
  -- Compact image of the low part of the disk.
  have closedLow : IsClosed (closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ) :=
    continuousG.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have compactLow : IsCompact (closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ) :=
    compactK.of_isClosed_subset closedLow inter_subset_left
  have compactS : IsCompact (u '' (closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ)) :=
    compactLow.image_of_continuousOn (continuousU.mono inter_subset_left)
  have z₀low : z₀∈closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ :=
    ⟨hz₀,show δ (u z₀)≤τ by rw [← ht]; linarith⟩
  have Sne : (u '' (closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ)).Nonempty := ⟨u z₀,z₀,z₀low,rfl⟩
  have inS {x : E} (hx : x∈u '' (closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ)) : t≤δ x ∧ δ x≤τ := by
    obtain ⟨z,⟨hzK,hzτ⟩,rfl⟩ := hx
    exact ⟨ht ▸ minLe z hzK,hzτ⟩
  have firstCont : Continuous (fun x => ‖fderiv ℝ δ x‖) :=
    (smoothδ.continuous_fderiv (by norm_num)).norm
  have secondCont : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ δ) x‖) :=
    ((smoothδ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).norm
  obtain ⟨x₁,hx₁,lowest⟩ := compactS.exists_isMinOn Sne firstCont.continuousOn
  obtain ⟨x₂,hx₂,highest⟩ := compactS.exists_isMaxOn Sne secondCont.continuousOn
  obtain ⟨c,hc⟩ : ∃ c : ℝ,c=‖fderiv ℝ δ x₁‖ := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M : ℝ,M=‖fderiv ℝ (fderiv ℝ δ) x₂‖ := ⟨_,rfl⟩
  have cpos : 0<c := by
    obtain ⟨l,h⟩ := inS hx₁
    rw [hc]
    exact norm_pos_iff.mpr (collar x₁ (tpos.trans_le l) (h.trans_lt τ1))
  have M0 : 0≤M := by rw [hM]; exact norm_nonneg (fderiv ℝ (fderiv ℝ δ) x₂)
  obtain ⟨Kc,hKc⟩ : ∃ K : ℝ,K=2/t+(2*M+M^2/c^2)/c^2 := ⟨_,rfl⟩
  have Kpos : 0<Kc := by rw [hKc]; positivity
  -- The perturbed function.
  obtain ⟨ε,hε⟩ : ∃ ε : ℝ,ε=(Real.exp (-Kc*t)-Real.exp (-Kc*τ))/2 := ⟨_,rfl⟩
  have gap : Real.exp (-Kc*τ)<Real.exp (-Kc*t) := Real.exp_lt_exp.mpr (by nlinarith)
  have εpos : 0<ε := by rw [hε]; linarith
  let F := fun z : ℂ => Real.exp (-Kc*(δ ∘ u) z)+ε*‖z‖^2
  have continuousF : ContinuousOn F (closedBall 0 1) :=
    (continuousOn_const.mul continuousG).rexp.add
      ((continuous_const.mul ((continuous_norm (E := ℂ)).pow 2)).continuousOn)
  obtain ⟨zε,hzε,maximum⟩ := compactK.exists_isMaxOn ⟨z₀,hz₀⟩ continuousF
  have maxLe (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : F z≤F zε := isMaxOn_iff.mp maximum z hz
  have lowerValue : Real.exp (-Kc*t)≤F zε := by
    have h := maxLe z₀ hz₀
    have hq : 0≤ε*‖z₀‖^2 := by positivity
    have : F z₀=Real.exp (-Kc*t)+ε*‖z₀‖^2 := by
      simp only [F,Function.comp_apply,ht]
    linarith
  have normBound : ‖zε‖≤1 := by simpa using hzε
  by_cases high : τ≤δ (u zε)
  · have small : Real.exp (-Kc*δ (u zε))≤Real.exp (-Kc*τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have q : ε*‖zε‖^2≤ε := by
      have : ‖zε‖^2≤1 := by nlinarith [norm_nonneg zε]
      nlinarith
    have : F zε≤Real.exp (-Kc*τ)+ε := by
      have hF : F zε=Real.exp (-Kc*δ (u zε))+ε*‖zε‖^2 := by simp only [F,Function.comp_apply]
      linarith
    linarith
  push Not at high
  have notSphere : zε∉sphere (0:ℂ) 1 := by
    intro h
    have := boundary zε h
    linarith
  have inBall : zε∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_ne normBound (fun h => notSphere (by simpa using h))
  have localMax : IsLocalMax F zε :=
    maximum.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds inBall) ball_subset_closedBall)
  have smoothUz := smoothU zε inBall
  have smoothG : ContDiffAt ℝ 2 (δ ∘ u) zε := (smoothδ.contDiffAt).comp zε smoothUz
  have smoothE : ContDiffAt ℝ 2 (fun z => Real.exp (-Kc*(δ ∘ u) z)) zε :=
    Real.contDiff_exp.contDiffAt.comp zε (contDiffAt_const.mul smoothG)
  have smoothQ : ContDiffAt ℝ 2 (fun z : ℂ => ε*‖z‖^2) zε :=
    contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt)
  have smoothF : ContDiffAt ℝ 2 F zε := smoothE.add smoothQ
  have test₁ := planeSecondPartial_nonpos_of_isLocalMax smoothF localMax 1
  have test₂ := planeSecondPartial_nonpos_of_isLocalMax smoothF localMax Complex.I
  have splitF (e : ℂ) : planeSecondPartial F zε e=
      planeSecondPartial (fun z => Real.exp (-Kc*(δ ∘ u) z)) zε e+2*ε*‖e‖^2 := by
    rw [← planeSecondPartial_norm_sq ε zε e]
    exact planeSecondPartial_add smoothE smoothQ e
  have expPart (e : ℂ) := planeSecondPartial_exp_neg_mul smoothG Kc e
  have chain (e : ℂ) : fderiv ℝ (δ ∘ u) zε e=fderiv ℝ δ (u zε) (fderiv ℝ u zε e) := by
    rw [fderiv_comp zε (smoothδ.differentiable (by norm_num) _)
      (smoothUz.differentiableAt (by norm_num))]
    rfl
  have second (e : ℂ) := planeSecondPartial_comp (smoothδ.contDiffAt) smoothUz e
  have xS : u zε∈u '' (closedBall (0:ℂ) 1∩(δ ∘ u)⁻¹' Iic τ) := ⟨zε,⟨hzε,high.le⟩,rfl⟩
  obtain ⟨tx,τx⟩ := inS xS
  have dpos : 0<δ (u zε) := tpos.trans_le tx
  have dlt : δ (u zε)<1 := τx.trans_lt τ1
  have Dlower : c≤‖fderiv ℝ δ (u zε)‖ := by rw [hc]; exact isMinOn_iff.mp lowest _ xS
  have Qupper : ‖fderiv ℝ (fderiv ℝ δ) (u zε)‖≤M := by rw [hM]; exact isMaxOn_iff.mp highest _ xS
  have large : 2/δ (u zε)+(2*M+M^2/c^2)/c^2≤Kc := by
    rw [hKc]
    have : 2/δ (u zε)≤2/t := div_le_div_of_nonneg_left (by norm_num) tpos tx
    linarith
  have bracket := conformal_barrier_bracket_nonneg (fderiv ℝ (fderiv ℝ δ) (u zε))
    (fderiv ℝ δ (u zε)) Qupper Dlower cpos dpos dlt.le large
    (meanConvex (u zε) dpos dlt) (conformal zε inBall).1 (conformal zε inBall).2
  have pde := harmonic zε inBall
  have gradientValue : fderiv ℝ δ (u zε) ((toDual ℝ E).symm (fderiv ℝ δ (u zε)))=
      ‖fderiv ℝ δ (u zε)‖^2 := by
    have h := toDual_symm_apply (𝕜 := ℝ) (E := E) (x := (toDual ℝ E).symm (fderiv ℝ δ (u zε)))
      (y := fderiv ℝ δ (u zε))
    rw [← h,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  have laplaceU : fderiv ℝ δ (u zε) (planeSecondPartial u zε 1)+
      fderiv ℝ δ (u zε) (planeSecondPartial u zε Complex.I)=
      2*(fderiv ℝ δ (u zε) (fderiv ℝ u zε 1))^2/δ (u zε)+
        2*(fderiv ℝ δ (u zε) (fderiv ℝ u zε Complex.I))^2/δ (u zε)-
        (‖fderiv ℝ u zε 1‖^2+‖fderiv ℝ u zε Complex.I‖^2)/δ (u zε)*‖fderiv ℝ δ (u zε)‖^2 := by
    rw [← map_add,pde]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,gradientValue]
    ring
  have sumExp : planeSecondPartial (fun z => Real.exp (-Kc*(δ ∘ u) z)) zε 1+
      planeSecondPartial (fun z => Real.exp (-Kc*(δ ∘ u) z)) zε Complex.I=
      Kc*Real.exp (-Kc*δ (u zε))*
        (-(fderiv ℝ (fderiv ℝ δ) (u zε) (fderiv ℝ u zε 1) (fderiv ℝ u zε 1)+
          fderiv ℝ (fderiv ℝ δ) (u zε) (fderiv ℝ u zε Complex.I) (fderiv ℝ u zε Complex.I))+
        (‖fderiv ℝ u zε 1‖^2+‖fderiv ℝ u zε Complex.I‖^2)*‖fderiv ℝ δ (u zε)‖^2/δ (u zε)+
        (Kc-2/δ (u zε))*((fderiv ℝ δ (u zε) (fderiv ℝ u zε 1))^2+
          (fderiv ℝ δ (u zε) (fderiv ℝ u zε Complex.I))^2)) := by
    rw [expPart,expPart,second,second,chain,chain]
    simp only [Function.comp_apply]
    linear_combination (-Kc*Real.exp (-Kc*δ (u zε)))*laplaceU
  have nonneg : 0≤planeSecondPartial (fun z => Real.exp (-Kc*(δ ∘ u) z)) zε 1+
      planeSecondPartial (fun z => Real.exp (-Kc*(δ ∘ u) z)) zε Complex.I := by
    rw [sumExp]
    exact mul_nonneg (mul_nonneg Kpos.le (Real.exp_pos _).le) bracket
  have total : planeSecondPartial F zε 1+planeSecondPartial F zε Complex.I≤0 := by linarith
  rw [splitF,splitF] at total
  have n1 : ‖(1:ℂ)‖^2=1 := by simp
  have nI : ‖Complex.I‖^2=1 := by simp
  rw [n1,nI] at total
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planeSecondPartial_add
#print axioms TwoAxisHelicoid.planeSecondPartial_norm_sq
#print axioms TwoAxisHelicoid.planeSecondPartial_exp_neg_mul
#print axioms TwoAxisHelicoid.conformal_barrier_disk_stays_in_core
