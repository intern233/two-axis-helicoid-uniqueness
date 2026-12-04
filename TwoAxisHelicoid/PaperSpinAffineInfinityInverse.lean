import TwoAxisHelicoid.PaperSpinAffineRamifiedAtlas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology Manifold ContDiff

theorem spinBranchPolynomial_reciprocal (S : Finset ℂ) (x : ℂ) (nx : x≠0) :
    spinBranchPolynomial S x=x^S.card*spinBranchReciprocal S x⁻¹ := by
  have factor (a : ℂ) : x-a=x*(1-a*x⁻¹) := by field_simp
  simp only [spinBranchPolynomial,spinBranchReciprocal,factor,Finset.prod_mul_distrib,Finset.prod_const]

def spinBranchInfinityRoot (S : Finset ℂ) (z : ℂ) := Complex.sqrt (spinBranchReciprocal S z)

theorem spinBranchInfinityRoot_analytic (S : Finset ℂ) : AnalyticAt ℂ (spinBranchInfinityRoot S) 0 := by
  have slit : spinBranchReciprocal S 0∈Complex.slitPlane := by simp [spinBranchReciprocal_zero]
  exact (Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)).comp
    (f:=spinBranchReciprocal S) (spinBranchReciprocal_analytic S 0)

def spinBranchInfinityRead (S : Finset ℂ) (g : ℕ) (q : ℂ × ℂ) := spinBranchInfinityRoot S q.1⁻¹*q.1^g/q.2

theorem spinBranchInfinityRead_formula (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) (q : SpinAffineSheet S)
    (nx : q.val.1≠0) (nu : spinBranchInfinityRoot S q.val.1⁻¹≠0) :
    let w := spinBranchInfinityRead S g q.val
    q.val.2≠0 ∧ w≠0 ∧ w^2=q.val.1⁻¹ ∧ spinBranchInfinityParam S g w=q.val := by
  intro w
  let x := q.val.1
  let y := q.val.2
  let u := spinBranchInfinityRoot S x⁻¹
  have nx' : x≠0 := nx
  have nu' : u≠0 := nu
  have square : y^2=x^(2*g+1)*u^2 := by
    rw [show u^2=spinBranchReciprocal S x⁻¹ from complex_sqrt_square _]
    rw [←size,←spinBranchPolynomial_reciprocal S x nx]
    exact q.property
  have ny : y≠0 := by
    intro zero
    apply mul_ne_zero (pow_ne_zero (2*g+1) nx') (pow_ne_zero 2 nu')
    rw [←square,zero]
    norm_num
  have nw : w≠0 := div_ne_zero (mul_ne_zero nu (pow_ne_zero _ nx)) ny
  have ws : w^2=x⁻¹ := by
    change (u*x^g/y)^2=x⁻¹
    rw [div_pow,mul_pow,square,←pow_mul,Nat.mul_comm g 2,pow_succ x (2*g)]
    field_simp
  refine ⟨ny,nw,ws,Prod.ext ?_ ?_⟩
  · change (w^2)⁻¹=x
    rw [ws,inv_inv]
  · change spinBranchInfinityRoot S (w^2)/w^(2*g+1)=y
    rw [pow_succ w (2*g),pow_mul w 2 g,ws]
    change u/(x⁻¹^g*(u*x^g/y))=y
    rw [inv_pow]
    field_simp

theorem spinBranchInfinityRead_param (S : Finset ℂ) (g : ℕ) (w : ℂ) (nw : w≠0)
    (unit : spinBranchInfinityRoot S (w^2)≠0) :
    spinBranchInfinityRead S g (spinBranchInfinityParam S g w)=w := by
  change spinBranchInfinityRoot S ((w^2)⁻¹)⁻¹ * ((w^2)⁻¹)^g / (spinBranchInfinityRoot S (w^2)/w^(2*g+1))=w
  rw [inv_inv,inv_pow,←pow_mul,pow_succ w (2*g)]
  field_simp

/-- Properness of the finite affine projection. Compactness of the full
preimage follows from the actual square relation, which bounds the second
coordinate over each compact set of base values. -/
theorem spinAffine_projection_proper (S : Finset ℂ) : IsProperMap (fun q : SpinAffineSheet S=>q.val.1) := by
  have px : Continuous (fun q : SpinAffineSheet S=>q.val.1) := continuous_fst.comp continuous_subtype_val
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨px,?_⟩
  intro K hK
  have cont : Continuous (spinBranchPolynomial S) := continuous_iff_continuousAt.2 fun z=>(spinBranchPolynomial_analytic S z).continuousAt
  obtain ⟨R,bound⟩ := (hK.image cont).isBounded.exists_norm_le
  let M := max R 1
  have cover : (fun q : SpinAffineSheet S=>q.val.1) ⁻¹' K ⊆ Subtype.val ⁻¹' (K ×ˢ Metric.closedBall (0:ℂ) M) := by
    intro q hq
    refine ⟨hq,mem_closedBall_zero_iff.mpr ?_⟩
    have b := bound _ ⟨q.val.1,hq,rfl⟩
    have relation := congrArg norm (show q.val.2^2=spinBranchPolynomial S q.val.1 from q.property)
    rw [norm_pow] at relation
    change ‖q.val.2‖≤max R 1
    by_contra hg
    have big := lt_of_not_ge hg
    have gt : 1<‖q.val.2‖ := lt_of_le_of_lt (le_max_right _ _) big
    have more : R<‖q.val.2‖ := lt_of_le_of_lt (le_max_left _ _) big
    nlinarith
  have compact := (spinAffineSheet_closed S).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    (hK.prod (isCompact_closedBall (0:ℂ) M))
  exact compact.of_isClosed_subset (hK.isClosed.preimage px) cover

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchInfinityRead_formula
#print axioms TwoAxisHelicoid.Paper.spinAffine_projection_proper

