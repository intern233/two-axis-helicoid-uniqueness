import TwoAxisHelicoid.PaperQuadraticLineRootCover
import TwoAxisHelicoid.PaperTorusDoubleCoverClassification

/-! Arbitrary actual torus spin-line squares: all double-cover conditions
are deduced from the ordinary line-bundle and quadratic-map hypotheses. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1500000

variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- The dz-root cover of any nondegenerate quadratic line map is one of
the explicit lattice-sign covers. In particular the conclusion does not
assume the existence of a cover or a monodromy character. -/
theorem torus_quadratic_line_root_classification
    (Q : Bundle.TotalSpace ℂ E → ℂ) (hQ : Continuous Q)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩)
    (hsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩)) :
    ∃ χ : L.lattice →+ ZMod 2, ∃ H : LatticeSignCover L χ ≃ₜ QuadraticLineRoots E Q,
      (∀ q,quadraticLineRootProjection E Q (H q)=latticeSignCoverProjection L χ q) ∧
      (∀ q,H (latticeSignCoverDeck L χ q)=quadraticLineRootDeck E Q hhom (H q)) := by
  obtain ⟨e₀,he₀⟩ := quadraticLineRootProjection_surjective E Q hsurj (periodTorusProjection L 0)
  exact torus_double_cover_classification L (quadraticLineRootProjection E Q)
    (quadraticLineRootProjection_isCoveringMap E Q hQ hhom hsurj)
    (quadraticLineRootDeck E Q hhom) (quadraticLineRootNeg_involutive E Q hhom)
    (quadraticLineRootDeck_free E Q hhom) (quadraticLineRootProjection_fibers E Q hhom hsurj) e₀ he₀

variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)

def torusSpinSquareCoefficient (v : Bundle.TotalSpace ℂ E) : ℂ :=
  (show ℂ →L[ℂ] ℂ from (μ v).2) 1

omit [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem torusSpinSquareCoefficient_continuous (hμ : Continuous μ) :
    Continuous (torusSpinSquareCoefficient L E μ) := by
  have h := (torusCotangentToProduct_analytic L).continuous.comp hμ
  exact h.snd.clm_apply continuous_const

variable (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ)

omit [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hhom in
theorem torusSpinSquareCoefficient_homogeneous (b : PeriodTorus L) (a : ℂ) (v : E b) :
    torusSpinSquareCoefficient L E μ ⟨b,a • v⟩=a^2*torusSpinSquareCoefficient L E μ ⟨b,v⟩ := by
  exact congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) (hhom b a v)

omit [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hbase hsurj in
theorem torusSpinSquareCoefficient_fiber_surjective (b : PeriodTorus L) :
    Function.Surjective (fun v : E b => torusSpinSquareCoefficient L E μ ⟨b,v⟩) := by
  intro c
  obtain ⟨⟨q,v⟩,hv⟩ := hsurj ⟨b,c • ContinuousLinearMap.id ℂ ℂ⟩
  have hq : q=b := (hbase ⟨q,v⟩).symm.trans (congrArg Bundle.TotalSpace.proj hv)
  subst q
  refine ⟨v,?_⟩
  have he := congrArg (fun w : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from w.2) 1) hv
  change (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2) 1=c
  simpa only [smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one] using he

omit [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hbase in
theorem torusSpinSquareCoefficient_one_iff (v : Bundle.TotalSpace ℂ E) :
    torusSpinSquareCoefficient L E μ v=1 ↔ μ v=⟨v.1,ContinuousLinearMap.id ℂ ℂ⟩ := by
  constructor
  · intro h
    apply (Bundle.TotalSpace.toProd (PeriodTorus L) (ℂ →L[ℂ] ℂ)).injective
    apply Prod.ext (hbase v)
    apply ContinuousLinearMap.ext
    intro z
    let A : ℂ →L[ℂ] ℂ := (show ℂ →L[ℂ] ℂ from (μ v).2)
    change A z=z
    calc
      A z=A (z • (1 : ℂ)) := by rw [smul_eq_mul,mul_one]
      _=z • A 1 := map_smul A _ _
      _=z := by change z*torusSpinSquareCoefficient L E μ v=z;rw [h,mul_one]
  · intro h
    change (show ℂ →L[ℂ] ℂ from (μ v).2) 1=1
    rw [h]
    rfl

include hbase hhom hsurj in
/-- The actual cotangent-valued map from Definition 8.1 supplies the
nondegeneracy and covering conditions; none is an extra classification axiom. -/
theorem torus_spin_root_classification (hμ : Continuous μ) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ H : LatticeSignCover L χ ≃ₜ QuadraticLineRoots E (torusSpinSquareCoefficient L E μ),
        (∀ q,(H q).1.1=latticeSignCoverProjection L χ q) ∧
        (∀ q,(H (latticeSignCoverDeck L χ q)).1=⟨(H q).1.1,-(H q).1.2⟩) := by
  obtain ⟨χ,H,hb,hd⟩ := torus_quadratic_line_root_classification L E
    (torusSpinSquareCoefficient L E μ) (torusSpinSquareCoefficient_continuous L E μ hμ)
    (torusSpinSquareCoefficient_homogeneous L E μ hhom)
    (torusSpinSquareCoefficient_fiber_surjective L E μ hbase hsurj)
  refine ⟨χ,H,hb,?_⟩
  intro q
  exact congrArg Subtype.val (hd q)


/-- Literal roots of dz in the actual cotangent bundle. -/
abbrev TorusSpinDzRoots :=
  {v : Bundle.TotalSpace ℂ E // μ v=⟨v.1,ContinuousLinearMap.id ℂ ℂ⟩}

def torusSpinCoefficientRootsHomeomorph :
    QuadraticLineRoots E (torusSpinSquareCoefficient L E μ) ≃ₜ TorusSpinDzRoots L E μ where
  toFun r := ⟨r.1,(torusSpinSquareCoefficient_one_iff L E μ hbase r.1).mp r.2⟩
  invFun r := ⟨r.1,(torusSpinSquareCoefficient_one_iff L E μ hbase r.1).mpr r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

include hbase hhom hsurj in
/-- Classification stated with the literal cotangent equation μ(v)=dz,
with unchanged subspace topology and actual negation as deck action. -/
theorem torus_spin_literal_dz_root_classification (hμ : Continuous μ) :
    ∃ χ : L.lattice →+ ZMod 2,∃ H : LatticeSignCover L χ ≃ₜ TorusSpinDzRoots L E μ,
      (∀ q,(H q).1.1=latticeSignCoverProjection L χ q) ∧
      (∀ q,(H (latticeSignCoverDeck L χ q)).1=⟨(H q).1.1,-(H q).1.2⟩) := by
  obtain ⟨χ,H,hb,hd⟩ := torus_spin_root_classification L E μ hbase hhom hsurj hμ
  refine ⟨χ,H.trans (torusSpinCoefficientRootsHomeomorph L E μ hbase),hb,hd⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torus_quadratic_line_root_classification
#print axioms TwoAxisHelicoid.Paper.torusSpinSquareCoefficient_one_iff
#print axioms TwoAxisHelicoid.Paper.torus_spin_root_classification

#print axioms TwoAxisHelicoid.Paper.torus_spin_literal_dz_root_classification
