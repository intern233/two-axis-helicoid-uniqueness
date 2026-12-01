import TwoAxisHelicoid.TubeNormalCoordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
Crossing data of a push-off disk with a segment leaving the base disk.

This turns the crossing hypothesis of `loop_linking_spanning_disk_linked` into
data the CM configurations provide directly.

* `loop_linking_pushoff_single_crossing`: let `φ` be a `C²` disk with unit
  normal `n` (normal to `dφ` near `z₀`), immersed at the interior point `z₀`,
  and let the segment `[φ z₀, φ z₀ + e]` leave `φ z₀` transversally on the side
  of `n` (`⟪n z₀, e⟫ > 0`) and meet `φ(D̄)` only at its foot. Then for every
  small `ℓ > 0` the push-off `φ + 3ℓ n` meets the segment at exactly one point
  of the closed disk, an interior point, and crosses it transversally.
  Proof: the distance coordinate `τ` of `normal_coordinate_data`
  (TubeNormalCoordinates, inverse function theorem for `(z,s) ↦ φ z + s n z`)
  increases strictly along the segment near its foot (its derivative there is
  `⟪n, e⟫ > 0`), so `τ = 3ℓ` has exactly one solution near the foot; crossings
  away from the foot are excluded by compactness; transversality follows by
  differentiating `τ ∘ normal map = snd` and `ζ ∘ normal map = fst`.
* `loop_linking_tangent_of_ball`: the normal of an interior ball condition is
  orthogonal to the derivative of any map into the surface (a local maximum
  argument); it supplies the tangency hypothesis from the F6 data.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric InnerProductSpace Function
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Ball condition ⇒ tangency.** If the ball of radius `r/2` about
`φ z + (r/2) n` contains no point of `K`, and `φ` maps a neighbourhood of `z`
into `K`, then the unit vector `n` is orthogonal to `dφ(z)`. -/
theorem loop_linking_tangent_of_ball {K : Set 𝔼} {φ : ℂ → 𝔼} {z : ℂ} {n : 𝔼}
    (hφ : DifferentiableAt ℝ φ z) (near : ∀ᶠ w in 𝓝 z,φ w∈K) (hn : ‖n‖=1) {r : ℝ} (hr : 0< r)
    (free : ∀ y∈K,r/2≤dist (φ z+(r/2)•n) y) (v : ℂ) :
    ⟪n,fderiv ℝ φ z v⟫=0 := by
  have hline : HasDerivAt (fun t : ℝ => z+t•v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hw : HasDerivAt (fun t : ℝ => φ (z+t•v)) (fderiv ℝ φ z v) 0 :=
    hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  obtain ⟨w,hwdef⟩ : ∃ w : ℝ → 𝔼,∀ t,w t=φ (z+t•v)-φ z := ⟨_,fun _ => rfl⟩
  have hw' : HasDerivAt w (fderiv ℝ φ z v) 0 := by
    rw [show w=fun t => φ (z+t•v)-φ z from funext hwdef]
    exact hw.sub_const (φ z)
  have w0 : w 0=0 := by rw [hwdef,zero_smul,add_zero,sub_self]
  have hg : HasDerivAt (fun t => ⟪n,w t⟫-‖w t‖^2/r) (⟪n,fderiv ℝ φ z v⟫) 0 := by
    have h1 := (hasDerivAt_const (0:ℝ) n).inner ℝ hw'
    have h2 := hw'.norm_sq.div_const r
    have h3 := h1.fun_sub h2
    have hv : ⟪n,fderiv ℝ φ z v⟫+⟪(0:𝔼),w 0⟫-2*⟪w 0,fderiv ℝ φ z v⟫/r=⟪n,fderiv ℝ φ z v⟫ := by
      rw [w0,inner_zero_left,inner_zero_left,mul_zero,zero_div,add_zero,sub_zero]
    convert h3.congr_deriv hv using 1
  have hmax : IsLocalMax (fun t => ⟪n,w t⟫-‖w t‖^2/r) 0 := by
    have hlim : Tendsto (fun t : ℝ => z+t•v) (𝓝 0) (𝓝 z) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [hlim.eventually near] with t ht
    rw [w0,inner_zero_right,norm_zero]
    have hd := free _ ht
    rw [dist_eq_norm] at hd
    have hsq := pow_le_pow_left₀ (by positivity) hd 2
    rw [show φ z+(r/2)•n-φ (z+t•v)=(r/2)•n-w t by rw [hwdef]; abel,norm_sub_sq_real,
      norm_smul,Real.norm_of_nonneg (by positivity),hn,mul_one,real_inner_smul_left] at hsq
    have key : ⟪n,w t⟫*r≤‖w t‖^2 := by nlinarith
    have : ⟪n,w t⟫≤‖w t‖^2/r := (le_div_iff₀ hr).mpr key
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_zero]
    linarith
  exact hmax.hasDerivAt_eq_zero hg

/-- **Push-off persistence.** A segment leaving an interior point of a `C²`
immersed disk transversally on the side of its unit normal, and meeting the
closed disk only at its foot, is crossed by every small push-off of the disk
at exactly one point, an interior point, and transversally. -/
theorem loop_linking_pushoff_single_crossing {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ 2 φ)
    (smoothn : ContDiff ℝ 2 n) {z₀ : ℂ} (hz₀ : z₀∈ball (0:ℂ) 1)
    (unit : ∀ᶠ z in 𝓝 z₀,‖n z‖=1) (tangent : ∀ᶠ z in 𝓝 z₀,∀ v,⟪n z,fderiv ℝ φ z v⟫=0)
    (immersed : Injective (fderiv ℝ φ z₀)) {e : 𝔼} (side : 0<⟪n z₀,e⟫)
    (only : ∀ z∈closedBall (0:ℂ) 1,∀ t∈Icc (0:ℝ) 1,φ z=φ z₀+t•e → z=z₀ ∧ t=0) :
    ∃ ℓ₁ : ℝ,0< ℓ₁ ∧ ∀ ℓ : ℝ,0< ℓ → ℓ< ℓ₁ → ∃ z₁∈ball (0:ℂ) 1,
      (∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈segment ℝ (φ z₀) (φ z₀+e) ↔ z=z₁) ∧
      ∀ ζ : ℂ,∀ s : ℝ,fderiv ℝ (fun w => φ w+(3*ℓ)•n w) z₁ ζ=s•e → ζ=0 := by
  have parallel : Injective (fderiv ℝ φ z₀+(0:ℝ)•fderiv ℝ n z₀) := by
    have e0 : fderiv ℝ φ z₀+(0:ℝ)•fderiv ℝ n z₀=fderiv ℝ φ z₀ :=
      ContinuousLinearMap.ext fun v => by simp
    rw [e0]
    exact immersed
  obtain ⟨D⟩ := normal_coordinate_data (P := φ) (N := n) (z₀ := z₀) (t₀ := 0) (n := 2) le_rfl
    (Eventually.of_forall fun _ => smoothφ.contDiffAt)
    (Eventually.of_forall fun _ => smoothn.contDiffAt) unit tangent parallel
  have hx₀ : φ z₀+(0:ℝ)•n z₀=φ z₀ := by rw [zero_smul,add_zero]
  have cζ : D.ζ (φ z₀)=z₀ := by simpa only [hx₀] using D.center_ζ
  have cτ : D.τ (φ z₀)=0 := by simpa only [hx₀] using D.center_τ
  -- the segment
  obtain ⟨κ,hκ⟩ : ∃ κ : ℝ → 𝔼,∀ t,κ t=φ z₀+t•e := ⟨_,fun _ => rfl⟩
  have κfun : κ=fun t => φ z₀+t•e := funext hκ
  have κ0 : κ 0=φ z₀ := by rw [hκ,zero_smul,add_zero]
  have κc : Continuous κ := by
    rw [κfun]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have κt : Tendsto κ (𝓝 0) (𝓝 (φ z₀+(0:ℝ)•n z₀)) := by
    rw [hx₀,← κ0]
    exact κc.tendsto 0
  have κd : ∀ t,HasDerivAt κ e t := fun t => by
    rw [κfun]
    simpa using ((hasDerivAt_id t).smul_const e).const_add (φ z₀)
  have seg : ∀ x,x∈segment ℝ (φ z₀) (φ z₀+e) ↔ ∃ t∈Icc (0:ℝ) 1,κ t=x := by
    intro x
    rw [segment_eq_image',add_sub_cancel_left]
    simp only [Set.mem_image,hκ]
  -- the distance coordinate increases along the segment near its foot
  have ζc : ContinuousAt D.ζ (φ z₀) := by
    have := D.smooth_ζ.self_of_nhds.continuousAt
    rwa [hx₀] at this
  have ζκ : ContinuousAt (fun t => D.ζ (κ t)) 0 := by
    apply ContinuousAt.comp (f := κ) (g := D.ζ) _ κc.continuousAt
    rw [κ0]
    exact ζc
  have gc : ContinuousAt (fun t => ⟪n (D.ζ (κ t)),e⟫) 0 :=
    (smoothn.continuous.continuousAt.comp (f := fun t => D.ζ (κ t)) ζκ).inner continuousAt_const
  have gpos : ∀ᶠ t in 𝓝 (0:ℝ),0<⟪n (D.ζ (κ t)),e⟫ :=
    continuousAt_const.eventually_lt gc (by
      show (0:ℝ)<⟪n (D.ζ (κ 0)),e⟫
      rw [κ0,cζ]
      exact side)
  obtain ⟨ρ₀,hρ₀,box⟩ := Metric.eventually_nhds_iff.mp D.left
  have hball : ‖z₀‖<1 := mem_ball_zero_iff.mp hz₀
  obtain ⟨ρ,hρ⟩ : ∃ ρ,ρ=min ρ₀ (1-‖z₀‖) := ⟨_,rfl⟩
  have hρpos : 0< ρ := by rw [hρ]; exact lt_min hρ₀ (by linarith)
  have ρle₀ : ρ≤ρ₀ := by rw [hρ]; exact min_le_left _ _
  have ρle₁ : ρ≤1-‖z₀‖ := by rw [hρ]; exact min_le_right _ _
  have ζclose : ∀ᶠ t in 𝓝 (0:ℝ),dist (D.ζ (κ t)) z₀< ρ := by
    have := ζκ.tendsto
    rw [κ0,cζ] at this
    exact this (ball_mem_nhds z₀ hρpos)
  have good := κt.eventually (D.smooth_τ.and (D.gradient.and (D.smooth_ζ.and D.right)))
  obtain ⟨ε₁,hε₁,hall⟩ := Metric.eventually_nhds_iff.mp (good.and (gpos.and ζclose))
  obtain ⟨t₂,ht₂⟩ : ∃ t₂ : ℝ,t₂=min (ε₁/2) 1 := ⟨_,rfl⟩
  have ht₂pos : 0< t₂ := by rw [ht₂]; exact lt_min (half_pos hε₁) one_pos
  have ht₂1 : t₂≤1 := by rw [ht₂]; exact min_le_right _ _
  have inI : ∀ t∈Icc (0:ℝ) t₂,dist t 0< ε₁ := fun t ht => by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by rw [ht₂]; exact (min_le_left _ _).trans_lt (half_lt_self hε₁))
  obtain ⟨h,hh⟩ : ∃ h : ℝ → ℝ,∀ t,h t=D.τ (κ t) := ⟨_,fun _ => rfl⟩
  have hderiv : ∀ t∈Icc (0:ℝ) t₂,HasDerivAt h ⟪n (D.ζ (κ t)),e⟫ t := by
    intro t ht
    obtain ⟨⟨sτ,grad,_,_⟩,_,_⟩ := hall (inI t ht)
    have hτ : HasFDerivAt D.τ (fderiv ℝ D.τ (κ t)) (κ t) :=
      (sτ.differentiableAt (by norm_num)).hasFDerivAt
    have hv : fderiv ℝ D.τ (κ t) e=⟪n (D.ζ (κ t)),e⟫ := by rw [grad,innerSL_apply_apply]
    have hc := (hτ.comp_hasDerivAt t (κd t)).congr_deriv hv
    rw [show h=D.τ ∘ κ from funext hh]
    exact hc
  have hcont : ContinuousOn h (Icc 0 t₂) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn h (Icc 0 t₂) := strictMonoOn_of_deriv_pos (convex_Icc 0 t₂) hcont
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      exact (hall (inI t ht')).2.1)
  have h0 : h 0=0 := by rw [hh,κ0,cτ]
  have ht2pos : 0< h t₂ := by
    have := hmono ⟨le_rfl,ht₂pos.le⟩ ⟨ht₂pos.le,le_rfl⟩ ht₂pos
    rwa [h0] at this
  -- crossings away from the foot are excluded by compactness
  obtain ⟨B,hB⟩ : ∃ B : Set (ℂ × ℝ),
      B=(closedBall (0:ℂ) 1 ×ˢ Icc (0:ℝ) 1)∩{q | ρ≤dist q.1 z₀ ∨ t₂≤q.2} := ⟨_,rfl⟩
  have Bc : IsCompact B := by
    rw [hB]
    exact ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const (continuous_fst.dist continuous_const)).union
        (isClosed_le continuous_const continuous_snd))
  have Fc : Continuous fun q : ℂ × ℝ => ‖φ q.1-κ q.2‖ :=
    ((smoothφ.continuous.comp continuous_fst).sub (κc.comp continuous_snd)).norm
  obtain ⟨m,hm,hmB⟩ : ∃ m>0,∀ q∈B,m≤‖φ q.1-κ q.2‖ := by
    rcases B.eq_empty_or_nonempty with hBe|hBne
    · exact ⟨1,one_pos,fun q hq => by rw [hBe] at hq; exact hq.elim⟩
    · obtain ⟨q₀,hq₀,hmin⟩ := Bc.exists_isMinOn hBne Fc.continuousOn
      refine ⟨‖φ q₀.1-κ q₀.2‖,?_,fun q hq => isMinOn_iff.mp hmin q hq⟩
      apply norm_pos_iff.mpr
      intro hzero
      rw [hB] at hq₀
      obtain ⟨⟨h1,h2⟩,h3⟩ := hq₀
      obtain ⟨e1,e2⟩ := only q₀.1 h1 q₀.2 h2 (by rw [← hκ]; exact sub_eq_zero.mp hzero)
      rcases h3 with h3|h3
      · rw [e1,dist_self] at h3
        linarith
      · rw [e2] at h3
        linarith
  obtain ⟨Cn,hCn⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    smoothn.continuous.continuousOn
  obtain ⟨Bn,hBn⟩ : ∃ Bn : ℝ,Bn=max Cn 1 := ⟨_,rfl⟩
  have hBnpos : 0< Bn := by rw [hBn]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnB : ∀ z∈closedBall (0:ℂ) 1,‖n z‖≤Bn := fun z hz => by
    rw [hBn]; exact (hCn z hz).trans (le_max_left _ _)
  refine ⟨min (ρ/3) (min (h t₂/3) (m/(3*Bn))),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),?_⟩
  intro ℓ hℓ hℓ₁
  have l1 : 3*ℓ< ρ := by have := hℓ₁.trans_le (min_le_left _ _); linarith
  have l2 : 3*ℓ< h t₂ := by
    have := hℓ₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have l3 : 3*ℓ*Bn< m := by
    have := hℓ₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  -- the crossing parameter and point
  obtain ⟨tℓ,htℓ,hhtℓ⟩ := intermediate_value_Icc ht₂pos.le hcont
    (show 3*ℓ∈Icc (h 0) (h t₂) from ⟨by rw [h0]; positivity,l2.le⟩)
  obtain ⟨⟨sτ,grad,sζ,right⟩,gp,zc⟩ := hall (inI tℓ htℓ)
  obtain ⟨z₁,hz₁⟩ : ∃ z₁,z₁=D.ζ (κ tℓ) := ⟨_,rfl⟩
  rw [← hz₁] at gp zc right grad
  have z₁ball : z₁∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have e1 : ‖z₁‖≤‖z₁-z₀‖+‖z₀‖ := by
      have := norm_add_le (z₁-z₀) z₀
      rwa [sub_add_cancel] at this
    rw [← dist_eq_norm] at e1
    linarith
  have hτℓ : D.τ (κ tℓ)=3*ℓ := by rw [← hh]; exact hhtℓ
  have Sz₁ : φ z₁+(3*ℓ)•n z₁=κ tℓ := by
    simp only [normalMap,hτℓ] at right
    exact right
  have tℓ1 : tℓ∈Icc (0:ℝ) 1 := ⟨htℓ.1,htℓ.2.trans ht₂1⟩
  have inBox : ∀ z,dist z z₀< ρ → dist (z,3*ℓ) (z₀,(0:ℝ))< ρ₀ := fun z hz => by
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    exact max_lt (hz.trans_le ρle₀) (l1.trans_le ρle₀)
  refine ⟨z₁,z₁ball,fun z hz => ⟨fun hmem => ?_,fun hz1 => ?_⟩,fun ζ s hs => ?_⟩
  · -- uniqueness of the crossing
    obtain ⟨t,ht,hκt⟩ := (seg _).mp hmem
    have notB : (z,t)∉B := by
      intro hzB
      have hle := hmB (z,t) hzB
      simp only at hle
      rw [hκt,show φ z-(φ z+(3*ℓ)•n z)= -((3*ℓ)•n z) by abel,norm_neg,norm_smul,
        Real.norm_of_nonneg (by positivity)] at hle
      have := hnB z hz
      nlinarith
    have hzt : dist z z₀< ρ ∧ t< t₂ := by
      by_contra hcon
      apply notB
      rw [hB]
      refine ⟨⟨hz,ht⟩,?_⟩
      by_cases hd : dist z z₀< ρ
      · exact Or.inr (not_lt.mp fun h' => hcon ⟨hd,h'⟩)
      · exact Or.inl (not_lt.mp hd)
    obtain ⟨bτ,bζ⟩ := box (inBox z hzt.1)
    simp only [normalMap] at bτ bζ
    rw [← hκt] at bτ bζ
    have tt : t=tℓ := hmono.injOn ⟨ht.1,hzt.2.le⟩ htℓ (by rw [hh,hh,bτ,hτℓ])
    rw [← bζ,tt,← hz₁]
  · -- the crossing point lies on the segment
    rw [hz1]
    exact (seg _).mpr ⟨tℓ,tℓ1,Sz₁.symm⟩
  · -- transversality
    have boxNear : ∀ᶠ q in 𝓝 (z₁,3*ℓ),D.τ (normalMap φ n q)=q.2 ∧ D.ζ (normalMap φ n q)=q.1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr (inBox z₁ zc))] with q hqb
      exact box (mem_ball.mp hqb)
    have hN := normalMap_hasFDerivAt (P := φ) (N := n) (t := 3*ℓ)
      (smoothφ.differentiable (by norm_num) z₁) (smoothn.differentiable (by norm_num) z₁)
    have hx : normalMap φ n (z₁,3*ℓ)=κ tℓ := Sz₁
    have hτx : HasFDerivAt D.τ (fderiv ℝ D.τ (κ tℓ)) (normalMap φ n (z₁,3*ℓ)) := by
      rw [hx]
      exact (sτ.differentiableAt (by norm_num)).hasFDerivAt
    have hζx : HasFDerivAt D.ζ (fderiv ℝ D.ζ (κ tℓ)) (normalMap φ n (z₁,3*ℓ)) := by
      rw [hx]
      exact (sζ.differentiableAt (by norm_num)).hasFDerivAt
    have dτ := (hτx.comp (z₁,3*ℓ) hN).unique
      (hasFDerivAt_snd.congr_of_eventuallyEq (boxNear.mono fun q hq => hq.1))
    have dζ := (hζx.comp (z₁,3*ℓ) hN).unique
      (hasFDerivAt_fst.congr_of_eventuallyEq (boxNear.mono fun q hq => hq.2))
    have hS : fderiv ℝ (fun w => φ w+(3*ℓ)•n w) z₁ ζ=normalMapDerivative φ n z₁ (3*ℓ) (ζ,0) := by
      rw [normalMapDerivative_apply,zero_smul,add_zero]
      have hd : HasFDerivAt (fun w => φ w+(3*ℓ)•n w)
          (fderiv ℝ φ z₁+(3*ℓ)•fderiv ℝ n z₁) z₁ :=
        (smoothφ.differentiable (by norm_num) z₁).hasFDerivAt.fun_add
          ((smoothn.differentiable (by norm_num) z₁).hasFDerivAt.const_smul (3*ℓ))
      rw [hd.fderiv]
      simp
    rw [hS] at hs
    have k1 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L (ζ,0)) dτ
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_snd'] at k1
    rw [hs,grad,innerSL_apply_apply,real_inner_smul_right] at k1
    have hs0 : s=0 := (mul_eq_zero.mp k1).resolve_right gp.ne'
    rw [hs0,zero_smul] at hs
    have k2 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (ζ,0)) dζ
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',hs,map_zero] at k2
    exact k2.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_tangent_of_ball
#print axioms TwoAxisHelicoid.loop_linking_pushoff_single_crossing
