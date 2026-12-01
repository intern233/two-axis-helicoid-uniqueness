import TwoAxisHelicoid.PaperMultiplierSquareRootCover
import Mathlib.Analysis.Complex.SqrtDeriv

/-! Local continuous normalized square roots of nonvanishing coefficients.
The square-root branch is constructed explicitly, not included in the input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
set_option maxHeartbeats 1000000

theorem complex_sqrt_square (z : ℂ) : (Complex.sqrt z)^2=z :=
  Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ)≠0)

variable {B : Type*} [TopologicalSpace B]

/-- Every continuous nonzero coefficient has a local continuous inverse
square root. This is the elementary local step for a genuine quadratic line
map, including maps which are not initially holomorphic. -/
theorem continuous_nonzero_local_normalizer (c : B → ℂ) (hc : Continuous c)
    (hne : ∀ b,c b≠0) (b : B) :
    ∃ U : Set B, b∈U ∧ IsOpen U ∧ ∃ a : C(U,ℂ), ∀ x : U, (a x)^2*c x.1=1 := by
  let U : Set B := (fun x => c b/c x) ⁻¹' Complex.slitPlane
  have hd : Continuous (fun x => c b/c x) := continuous_const.div hc hne
  have hb : b∈U := by
    change c b/c b∈Complex.slitPlane
    rw [div_self (hne b)]
    exact Or.inl (by norm_num)
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage hd
  let a : C(U,ℂ) := ⟨fun x => Complex.sqrt ((c b)⁻¹)*Complex.sqrt (c b/c x.1),by
    apply continuous_const.mul
    exact Complex.continuousOn_sqrt.comp_continuous
      (hd.comp continuous_subtype_val) (fun x => x.2)⟩
  refine ⟨U,hb,hU,a,?_⟩
  intro x
  change (Complex.sqrt ((c b)⁻¹)*Complex.sqrt (c b/c x.1))^2*c x.1=1
  rw [mul_pow,complex_sqrt_square,complex_sqrt_square]
  field_simp [hne b,hne x.1]

/-- The explicit local model of a nondegenerate quadratic line map. -/
abbrev WeightedSquareRoots (c : B → ℂ) := {p : B × ℂ // p.2^2*c p.1=1}

def weightedSquareProjection (c : B → ℂ) (p : WeightedSquareRoots c) : B := p.1.1

theorem weightedSquareProjection_continuous (c : B → ℂ) :
    Continuous (weightedSquareProjection c) := continuous_fst.comp continuous_subtype_val


omit [TopologicalSpace B] in
theorem normalizer_ne_zero (c : B → ℂ) (a : B → ℂ)
    (ha : ∀ b,(a b)^2*c b=1) (b : B) : a b≠0 := by
  intro h
  have := ha b
  simp [h] at this

/-- A chosen local normalizer gives the actual two-sheeted chart. -/
def weightedSquareNormalizerHomeomorph (c : B → ℂ) (a : C(B,ℂ))
    (ha : ∀ b,(a b)^2*c b=1) : WeightedSquareRoots c ≃ₜ B × ComplexSquareOne where
  toFun r := (r.1.1,⟨r.1.2/a r.1.1,by
    have hn := normalizer_ne_zero c a ha r.1.1
    have hc : c r.1.1≠0 := by intro h; have := ha r.1.1; simp [h] at this
    rw [div_pow]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 hn)).mpr
    exact mul_right_cancel₀ hc (r.2.trans (ha r.1.1).symm)⟩)
  invFun p := ⟨(p.1,a p.1*p.2.1),by
    change (a p.1*p.2.1)^2*c p.1=1
    rw [mul_pow,p.2.2,mul_one]
    exact ha p.1⟩
  left_inv r := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change a r.1.1*(r.1.2/a r.1.1)=r.1.2
      exact mul_div_cancel₀ _ (normalizer_ne_zero c a ha r.1.1)
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change a p.1*p.2.1/a p.1=p.2.1
      exact mul_div_cancel_left₀ _ (normalizer_ne_zero c a ha p.1)
  continuous_toFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    exact ((continuous_snd.comp continuous_subtype_val).div
      (a.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (fun r => normalizer_ne_zero c a ha r.1.1)).subtype_mk _
  continuous_invFun := by
    exact (continuous_fst.prodMk ((a.continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def weightedSquareRestrictHomeomorph (c : B → ℂ) (U : Set B) :
    (weightedSquareProjection c ⁻¹' U) ≃ₜ WeightedSquareRoots (fun x : U => c x.1) where
  toFun r := ⟨(⟨r.1.1.1,r.2⟩,r.1.1.2),r.1.2⟩
  invFun r := ⟨⟨(r.1.1.1,r.1.2),r.2⟩,r.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The quadratic equation itself defines a covering space. Its local
trivializations are proved using a constructed inverse square root. -/
theorem weightedSquareProjection_isCoveringMap (c : B → ℂ) (hc : Continuous c)
    (hne : ∀ b,c b≠0) : IsCoveringMap (weightedSquareProjection c) := by
  intro b
  obtain ⟨U,hb,hU,a,ha⟩ := continuous_nonzero_local_normalizer c hc hne b
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=ComplexSquareOne)
  refine ⟨inferInstance,U,hb,hU,hU.preimage (weightedSquareProjection_continuous c),
    (weightedSquareRestrictHomeomorph c U).trans (weightedSquareNormalizerHomeomorph _ a ha),?_⟩
  intro x
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_nonzero_local_normalizer

#print axioms TwoAxisHelicoid.Paper.weightedSquareProjection_isCoveringMap
