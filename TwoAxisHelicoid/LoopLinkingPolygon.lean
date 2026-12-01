import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment

/-!
The solid-angle field of a closed polygon.

For a closed polygon `p 0, …, p m = p 0` in space and a point `x` off it, put
`aⱼ = pⱼ - x` as pure quaternions and `rⱼ = ‖aⱼ‖‖aⱼ₊₁‖ - aⱼ₊₁ aⱼ`. Each `rⱼ`
is a positive multiple of the unit quaternion turning the direction of `aⱼ`
into that of `aⱼ₊₁` along the shorter great circle (`‖aⱼ₊₁‖ rⱼ aⱼ =
‖aⱼ‖ aⱼ₊₁ rⱼ`, `loop_linking_factor_intertwine`). Their product
`R = rₘ₋₁ ⋯ r₀` therefore commutes with `a₀` (`loop_linking_chain_commute`),
so it lies in the plane spanned by `1` and `a₀`; its two coordinates
`(re R, -re (R a₀))` give a continuous complex function on space which
vanishes only on the polygon (`loop_linking_field_eq_zero`). Its argument is
half the solid angle subtended by the polygon, i.e. the classical
angle-valued function whose periods are linking numbers. Everything here is
algebra: no degree theory is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Quaternion Set Metric

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Space as the pure quaternions, linearly. -/
def loopLinkingPureLinear : 𝔼 →ₗ[ℝ] ℍ[ℝ] where
  toFun x := ⟨0,x 0,x 1,x 2⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- Space as the pure quaternions. -/
def loopLinkingPure : 𝔼 →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap loopLinkingPureLinear

@[simp] theorem loopLinkingPure_re (x : 𝔼) : (loopLinkingPure x).re = 0 := rfl
@[simp] theorem loopLinkingPure_imI (x : 𝔼) : (loopLinkingPure x).imI = x 0 := rfl
@[simp] theorem loopLinkingPure_imJ (x : 𝔼) : (loopLinkingPure x).imJ = x 1 := rfl
@[simp] theorem loopLinkingPure_imK (x : 𝔼) : (loopLinkingPure x).imK = x 2 := rfl

theorem loop_linking_pure_injective : Function.Injective loopLinkingPure := by
  intro x y h
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [loopLinkingPure_imI,loopLinkingPure_imJ,loopLinkingPure_imK] at h1 h2 h3
  ext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

theorem loop_linking_pure_ne_zero {x : 𝔼} (hx : x≠0) : loopLinkingPure x≠0 := fun h =>
  hx (loop_linking_pure_injective (h.trans (map_zero loopLinkingPure).symm))

/-- The squared norm of a pure quaternion through its three coordinates. -/
theorem loop_linking_norm_sq {u : ℍ[ℝ]} (hu : u.re=0) :
    ‖u‖*‖u‖=u.imI^2+u.imJ^2+u.imK^2 := by
  rw [← normSq_eq_norm_mul_self,normSq_def',hu]
  ring

/-- A pure quaternion squares to minus its squared norm. -/
theorem loop_linking_pure_mul_self {u : ℍ[ℝ]} (hu : u.re=0) :
    u*u= -((‖u‖*‖u‖ : ℝ) : ℍ[ℝ]) := by
  have hn := loop_linking_norm_sq hu
  ext
  · simp only [re_mul,re_neg,re_coe,hu,hn]
    ring
  · simp only [imI_mul,imI_neg,imI_coe,hu]
    ring
  · simp only [imJ_mul,imJ_neg,imJ_coe,hu]
    ring
  · simp only [imK_mul,imK_neg,imK_coe,hu]
    ring

/-- The half-way rotation factor carrying the direction of `u` to that of `v`. -/
def loopLinkingFactor (u v : ℍ[ℝ]) : ℍ[ℝ] := ((‖u‖*‖v‖ : ℝ) : ℍ[ℝ])-v*u

/-- The factor intertwines left multiplication by `u` with that by `v`, up
to the ratio of the norms. -/
theorem loop_linking_factor_intertwine {u v : ℍ[ℝ]} (hu : u.re=0) (hv : v.re=0) :
    ‖v‖ • (loopLinkingFactor u v*u)=‖u‖ • (v*loopLinkingFactor u v) := by
  have left : loopLinkingFactor u v*u=(‖u‖*‖v‖) • u+(‖u‖*‖u‖) • v := by
    rw [loopLinkingFactor,sub_mul,mul_assoc,loop_linking_pure_mul_self hu,mul_neg,sub_neg_eq_add,
      coe_mul_eq_smul,mul_coe_eq_smul]
  have right : v*loopLinkingFactor u v=(‖u‖*‖v‖) • v+(‖v‖*‖v‖) • u := by
    rw [loopLinkingFactor,mul_sub,← mul_assoc,loop_linking_pure_mul_self hv,neg_mul,sub_neg_eq_add,
      coe_mul_eq_smul,mul_coe_eq_smul]
  rw [left,right,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  rw [show ‖v‖*(‖u‖*‖v‖)=‖u‖*(‖v‖*‖v‖) by ring,show ‖v‖*(‖u‖*‖u‖)=‖u‖*(‖u‖*‖v‖) by ring]
  abel

/-- The factor vanishes only when the two vectors point in opposite
directions, i.e. when `x` lies on the segment. -/
theorem loop_linking_factor_eq_zero {P P' x : 𝔼}
    (h : loopLinkingFactor (loopLinkingPure (P-x)) (loopLinkingPure (P'-x))=0) :
    x∈segment ℝ P P' := by
  set U := loopLinkingPure (P-x)
  set V := loopLinkingPure (P'-x)
  have hre : ‖U‖*‖V‖-(V*U).re=0 := by
    have := congrArg (fun q : ℍ[ℝ] => q.re) h
    simpa only [loopLinkingFactor,re_sub,re_coe,re_zero] using this
  have hVU : (V*U).re= -((P-x) 0*(P'-x) 0+(P-x) 1*(P'-x) 1+(P-x) 2*(P'-x) 2) := by
    simp only [re_mul,U,V,loopLinkingPure_re,loopLinkingPure_imI,loopLinkingPure_imJ,
      loopLinkingPure_imK]
    ring
  have hU := loop_linking_norm_sq (show U.re=0 from loopLinkingPure_re _)
  have hV := loop_linking_norm_sq (show V.re=0 from loopLinkingPure_re _)
  simp only [U,V,loopLinkingPure_imI,loopLinkingPure_imJ,loopLinkingPure_imK] at hU hV
  set A := ‖U‖
  set B := ‖V‖
  have hsum : (B*(P-x) 0+A*(P'-x) 0)^2+(B*(P-x) 1+A*(P'-x) 1)^2+(B*(P-x) 2+A*(P'-x) 2)^2=0 := by
    linear_combination (-(B*B))*hU+(-(A*A))*hV+(2*A*B)*hre+(2*A*B)*hVU
  have c0 : B*(P-x) 0+A*(P'-x) 0=0 := by
    nlinarith [sq_nonneg (B*(P-x) 0+A*(P'-x) 0),sq_nonneg (B*(P-x) 1+A*(P'-x) 1),
      sq_nonneg (B*(P-x) 2+A*(P'-x) 2)]
  have c1 : B*(P-x) 1+A*(P'-x) 1=0 := by
    nlinarith [sq_nonneg (B*(P-x) 0+A*(P'-x) 0),sq_nonneg (B*(P-x) 1+A*(P'-x) 1),
      sq_nonneg (B*(P-x) 2+A*(P'-x) 2)]
  have c2 : B*(P-x) 2+A*(P'-x) 2=0 := by
    nlinarith [sq_nonneg (B*(P-x) 0+A*(P'-x) 0),sq_nonneg (B*(P-x) 1+A*(P'-x) 1),
      sq_nonneg (B*(P-x) 2+A*(P'-x) 2)]
  have vec : A • (P'-x)=B • (x-P) := by
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Fin.reduceFinMk] at c0 ⊢
      linear_combination c0
    · simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Fin.reduceFinMk] at c1 ⊢
      linear_combination c1
    · simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Fin.reduceFinMk] at c2 ⊢
      linear_combination c2
  apply mem_segment_iff_sameRay.mpr
  by_cases hA : A=0
  · have hU0 : U=0 := norm_eq_zero.mp hA
    have : P-x=0 := loop_linking_pure_injective (hU0.trans (map_zero loopLinkingPure).symm)
    exact Or.inl (by rw [← neg_sub,this,neg_zero])
  by_cases hB : B=0
  · have hV0 : V=0 := norm_eq_zero.mp hB
    have : P'-x=0 := loop_linking_pure_injective (hV0.trans (map_zero loopLinkingPure).symm)
    exact Or.inr (Or.inl this)
  exact Or.inr (Or.inr ⟨B,A,lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB),
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA),vec.symm⟩)

/-- Commuting with a nonzero pure quaternion forces membership in the plane
it spans with `1`; the two coordinates of that plane detect zero. -/
theorem loop_linking_commute_eq_zero {h a : ℍ[ℝ]} (ha : a.re=0) (ha0 : a≠0)
    (hc : h*a=a*h) (h1 : h.re=0) (h2 : (h*a).re=0) : h=0 := by
  have eI := congrArg (fun q : ℍ[ℝ] => q.imI) hc
  have eJ := congrArg (fun q : ℍ[ℝ] => q.imJ) hc
  have eK := congrArg (fun q : ℍ[ℝ] => q.imK) hc
  simp only [imI_mul,imJ_mul,imK_mul,ha,h1] at eI eJ eK
  simp only [re_mul,ha,h1] at h2
  have hpos : 0<a.imI^2+a.imJ^2+a.imK^2 := by
    rcases eq_or_lt_of_le (by positivity : (0:ℝ)≤a.imI^2+a.imJ^2+a.imK^2) with e|e
    · exfalso
      apply ha0
      have aI : a.imI=0 := by nlinarith [sq_nonneg a.imI,sq_nonneg a.imJ,sq_nonneg a.imK]
      have aJ : a.imJ=0 := by nlinarith [sq_nonneg a.imI,sq_nonneg a.imJ,sq_nonneg a.imK]
      have aK : a.imK=0 := by nlinarith [sq_nonneg a.imI,sq_nonneg a.imJ,sq_nonneg a.imK]
      exact Quaternion.ext_iff.mpr ⟨ha,aI,aJ,aK⟩
    · exact e
  have key : (h.imI^2+h.imJ^2+h.imK^2)*(a.imI^2+a.imJ^2+a.imK^2)=0 := by
    linear_combination (-(h.imI*a.imI+h.imJ*a.imJ+h.imK*a.imK))*h2+
      ((h.imJ*a.imK-h.imK*a.imJ)/2)*eI+((h.imK*a.imI-h.imI*a.imK)/2)*eJ+
      ((h.imI*a.imJ-h.imJ*a.imI)/2)*eK
  have hs := (mul_eq_zero.mp key).resolve_right hpos.ne'
  have hI : h.imI=0 := by nlinarith [sq_nonneg h.imI,sq_nonneg h.imJ,sq_nonneg h.imK]
  have hJ : h.imJ=0 := by nlinarith [sq_nonneg h.imI,sq_nonneg h.imJ,sq_nonneg h.imK]
  have hK : h.imK=0 := by nlinarith [sq_nonneg h.imI,sq_nonneg h.imJ,sq_nonneg h.imK]
  exact Quaternion.ext_iff.mpr ⟨h1,hI,hJ,hK⟩

/-- The partial products `rⱼ₋₁ ⋯ r₀` along the polygon `p`, seen from `x`. -/
def loopLinkingChain (p : ℕ → 𝔼) (x : 𝔼) : ℕ → ℍ[ℝ]
  | 0 => 1
  | j+1 => loopLinkingFactor (loopLinkingPure (p j-x)) (loopLinkingPure (p (j+1)-x))*
      loopLinkingChain p x j

@[simp] theorem loopLinkingChain_zero (p : ℕ → 𝔼) (x : 𝔼) : loopLinkingChain p x 0=1 := rfl

theorem loopLinkingChain_succ (p : ℕ → 𝔼) (x : 𝔼) (j : ℕ) :
    loopLinkingChain p x (j+1)=
      loopLinkingFactor (loopLinkingPure (p j-x)) (loopLinkingPure (p (j+1)-x))*
        loopLinkingChain p x j := rfl

theorem loop_linking_pure_sub_continuous (P : 𝔼) :
    Continuous fun x : 𝔼 => loopLinkingPure (P-x) :=
  loopLinkingPure.continuous.comp (continuous_const.sub continuous_id)

theorem loop_linking_factor_continuous (P P' : 𝔼) :
    Continuous fun x : 𝔼 => loopLinkingFactor (loopLinkingPure (P-x)) (loopLinkingPure (P'-x)) :=
  (Quaternion.continuous_coe.comp ((loop_linking_pure_sub_continuous P).norm.mul
    (loop_linking_pure_sub_continuous P').norm)).sub
    ((loop_linking_pure_sub_continuous P').mul (loop_linking_pure_sub_continuous P))

theorem loop_linking_chain_continuous (p : ℕ → 𝔼) (j : ℕ) :
    Continuous fun x => loopLinkingChain p x j := by
  induction j with
  | zero => exact continuous_const
  | succ j ih => exact (loop_linking_factor_continuous (p j) (p (j+1))).mul ih

/-- Along the chain the products intertwine `a₀` with `aⱼ`. -/
theorem loop_linking_chain_intertwine (p : ℕ → 𝔼) (x : 𝔼) :
    ∀ j : ℕ,(∀ i<j,p i≠x) →
      ‖loopLinkingPure (p 0-x)‖ • (loopLinkingPure (p j-x)*loopLinkingChain p x j)=
        ‖loopLinkingPure (p j-x)‖ • (loopLinkingChain p x j*loopLinkingPure (p 0-x))
  | 0,_ => by simp
  | j+1,hx => by
    have ih := loop_linking_chain_intertwine p x j (fun i hi => hx i (hi.trans (Nat.lt_succ_self j)))
    set a0 := loopLinkingPure (p 0-x)
    set a := loopLinkingPure (p j-x)
    set b := loopLinkingPure (p (j+1)-x)
    set c := loopLinkingChain p x j
    set r := loopLinkingFactor a b
    have ha : ‖a‖≠0 := norm_ne_zero_iff.mpr
      (loop_linking_pure_ne_zero (sub_ne_zero.mpr (hx j (Nat.lt_succ_self j))))
    have tw : ‖b‖ • (r*a)=‖a‖ • (b*r) :=
      loop_linking_factor_intertwine (loopLinkingPure_re _) (loopLinkingPure_re _)
    rw [loopLinkingChain_succ]
    refine smul_right_injective ℍ[ℝ] ha ?_
    change ‖a‖ • (‖a0‖ • (b*(r*c)))=‖a‖ • (‖b‖ • (r*c*a0))
    calc ‖a‖ • (‖a0‖ • (b*(r*c)))=‖a0‖ • ((‖a‖ • (b*r))*c) := by
          rw [smul_mul_assoc,mul_assoc,smul_comm]
      _=‖a0‖ • ((‖b‖ • (r*a))*c) := by rw [← tw]
      _=‖b‖ • (r*(‖a0‖ • (a*c))) := by rw [smul_mul_assoc,mul_smul_comm,smul_comm,mul_assoc]
      _=‖b‖ • (r*(‖a‖ • (c*a0))) := by rw [ih]
      _=‖a‖ • (‖b‖ • (r*c*a0)) := by rw [mul_smul_comm,smul_comm,mul_assoc]

theorem loop_linking_chain_ne_zero (p : ℕ → 𝔼) (x : 𝔼) :
    ∀ j : ℕ,(∀ i<j,x∉segment ℝ (p i) (p (i+1))) → loopLinkingChain p x j≠0
  | 0,_ => one_ne_zero
  | j+1,hx => by
    rw [loopLinkingChain_succ]
    exact mul_ne_zero (fun h => hx j (Nat.lt_succ_self j) (loop_linking_factor_eq_zero h))
      (loop_linking_chain_ne_zero p x j (fun i hi => hx i (hi.trans (Nat.lt_succ_self j))))

/-- For a closed polygon the full product commutes with `a₀`. -/
theorem loop_linking_chain_commute {p : ℕ → 𝔼} {m : ℕ} (close : p m=p 0) {x : 𝔼}
    (hx : ∀ i<m,p i≠x) (h0 : p 0≠x) :
    loopLinkingChain p x m*loopLinkingPure (p 0-x)=loopLinkingPure (p 0-x)*loopLinkingChain p x m := by
  have h := loop_linking_chain_intertwine p x m hx
  rw [close] at h
  have hn : ‖loopLinkingPure (p 0-x)‖≠0 :=
    norm_ne_zero_iff.mpr (loop_linking_pure_ne_zero (sub_ne_zero.mpr h0))
  exact (smul_right_injective ℍ[ℝ] hn h).symm

/-- The solid-angle field of the closed polygon `p 0, …, p m`. -/
def loopLinkingField (p : ℕ → 𝔼) (m : ℕ) (x : 𝔼) : ℂ :=
  Complex.equivRealProdCLM.symm ((loopLinkingChain p x m).re,
    -(loopLinkingChain p x m*loopLinkingPure (p 0-x)).re)

theorem loop_linking_field_continuous (p : ℕ → 𝔼) (m : ℕ) : Continuous (loopLinkingField p m) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((Quaternion.continuous_re.comp (loop_linking_chain_continuous p m)).prodMk
      (Quaternion.continuous_re.comp ((loop_linking_chain_continuous p m).mul
        (loop_linking_pure_sub_continuous (p 0)))).neg)

/-- The field of a closed polygon vanishes only on the polygon. -/
theorem loop_linking_field_eq_zero {p : ℕ → 𝔼} {m : ℕ} (close : p m=p 0) {x : 𝔼}
    (h : loopLinkingField p m x=0) : ∃ j<m,x∈segment ℝ (p j) (p (j+1)) := by
  by_contra hne
  push Not at hne
  have hre : (loopLinkingChain p x m).re=0 := by
    have := congrArg Complex.re h
    simpa only [loopLinkingField,Complex.equivRealProdCLM_symm_apply_re,Complex.zero_re] using this
  have him : (loopLinkingChain p x m*loopLinkingPure (p 0-x)).re=0 := by
    have := congrArg Complex.im h
    simpa only [loopLinkingField,Complex.equivRealProdCLM_symm_apply_im,Complex.zero_im,
      neg_eq_zero] using this
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst hm
    simp at hre
  have vert : ∀ i<m,p i≠x := fun i hi e => hne i hi (by rw [← e]; exact left_mem_segment ℝ _ _)
  have h0 : p 0≠x := vert 0 hm
  exact loop_linking_chain_ne_zero p x m hne (loop_linking_commute_eq_zero (loopLinkingPure_re _)
    (loop_linking_pure_ne_zero (sub_ne_zero.mpr h0)) (loop_linking_chain_commute close vert h0) hre him)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_factor_intertwine
#print axioms TwoAxisHelicoid.loop_linking_chain_commute
#print axioms TwoAxisHelicoid.loop_linking_field_continuous
#print axioms TwoAxisHelicoid.loop_linking_field_eq_zero
