import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.PositiveDomain
import TwoAxisHelicoid.Vendor.Plateau.Geometry.HarmonicMap.ConformalSource
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import TwoAxisHelicoid.Vendor.Plateau.Bundle.TangentOpenRestriction
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Operator.Gradient.Basic
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Chart Christoffel symbols of the actual conformal domain metric
`δ⁻² g` on the positive domain `U = {δ > 0}` of a smooth function on a
Euclidean model space. On the open subset every chart is the inclusion,
every chart frame vector is the model basis vector, and the actual Gram
matrix is `δ⁻²` times the constant Euclidean Gram matrix. The Christoffel
contraction is the conformal correction
`-(1/δ) (Dδ(v) w + Dδ(w) v - ⟪v,w⟫ ∇δ)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- On an open subset of the model space, the chart of a point is the
inclusion. -/
theorem opens_model_extChartAt_apply (U : TopologicalSpace.Opens V) (a x : U) :
    extChartAt 𝓘(ℝ,V) a x=(x : V) := by
  have h : extChartAt 𝓘(ℝ,V) a x=extChartAt 𝓘(ℝ,V) (a : V) (x : V) := rfl
  rw [h,extChartAt_model_space_eq_id]
  rfl

omit [FiniteDimensional ℝ V] in
theorem opens_model_extChartAt_symm_apply (U : TopologicalSpace.Opens V) (a : U)
    {y : V} (hy : y∈U) :
    (((extChartAt 𝓘(ℝ,V) a).symm y : U) : V)=y := by
  have nonempty : Nonempty U := ⟨a⟩
  have target : y∈(chartAt V a).target := by
    rw [TopologicalSpace.Opens.chartAt_eq]
    have source : ((⟨y,hy⟩ : U) : V)∈(chartAt V (a : V)).source := by simp
    simpa using (chartAt V (a : V)).map_subtype_source (hs := ⟨a⟩) source
  change ((chartAt V a).symm (𝓘(ℝ,V).symm y) : V)=y
  have hI : 𝓘(ℝ,V).symm y=y := rfl
  rw [hI]
  have key := (chartAt V (a : V)).subtypeRestr_symm_apply nonempty
    (by rw [← TopologicalSpace.Opens.chartAt_eq]; exact target)
  rw [TopologicalSpace.Opens.chartAt_eq]
  simpa using key

/-- On an open subset of the model space, every chart frame vector is the
model basis vector. -/
theorem opens_model_chartBasisVecFiber (U : TopologicalSpace.Opens V) (a x : U)
    (i : Fin (Module.finrank ℝ V)) :
    chartBasisVecFiber (I := 𝓘(ℝ,V)) a i x=chartModelBasis V i := by
  have hx : (x : V)∈(chartAt V (a : V)).source := by simp
  have hxU : x∈(chartAt V a).source := by
    rw [TopologicalSpace.Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source]
    exact hx
  change (trivializationAt V (TangentSpace 𝓘(ℝ,V) (M := U)) a).symmL ℝ x
      (chartModelBasis V i)=chartModelBasis V i
  rw [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ,V)) hxU,
    tangentCoordChange_opens (I := 𝓘(ℝ,V)) a x x hx]
  simp only [TangentBundle.coordChange_model_space]
  rfl

variable {δ : V → ℝ} (hδ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens V) (hU : ∀ x : V,x∈U ↔ 0<δ x)

/-- The actual Gram matrix of the conformal domain metric. -/
theorem canonical_domain_chartGramMatrix (a x : U) (i j : Fin (Module.finrank ℝ V)) :
    chartGramMatrix (I := 𝓘(ℝ,V))
        (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a x i j=
      (δ x)⁻¹^2*⟪chartModelBasis V i,chartModelBasis V j⟫ := by
  rw [chartGramMatrix_apply,canonicalPositiveDomainMetric_inner,
    SmoothRiemannianMetric.restrictOpen_inner,opens_model_chartBasisVecFiber,
    opens_model_chartBasisVecFiber]
  rfl

/-- The actual Gram coefficients agree near every point of the domain with
`δ⁻²` times the Euclidean Gram matrix of the model basis. -/
theorem canonical_domain_chartGramOnE_eventually (a x₀ : U) (i j : Fin (Module.finrank ℝ V)) :
    chartGramOnE (I := 𝓘(ℝ,V)) (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
        a i j =ᶠ[𝓝 (x₀ : V)]
      fun y => (δ y)⁻¹^2*⟪chartModelBasis V i,chartModelBasis V j⟫ := by
  filter_upwards [U.isOpen.mem_nhds x₀.2] with y hy
  rw [chartGramOnE_def,canonical_domain_chartGramMatrix,opens_model_extChartAt_symm_apply U a hy]

theorem canonical_domain_partialDeriv (a x₀ : U) (i j k : Fin (Module.finrank ℝ V)) :
    partialDeriv (E := V) k
        (chartGramOnE (I := 𝓘(ℝ,V)) (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
          a i j) (x₀ : V)=
      ⟪chartModelBasis V i,chartModelBasis V j⟫*
        fderiv ℝ (fun y => (δ y)⁻¹^2) (x₀ : V) (chartModelBasis V k) := by
  have smooth : ContDiff ℝ ∞ δ := contMDiff_iff_contDiff.mp hδ
  have nonzero : δ x₀≠0 := ((hU x₀).mp x₀.2).ne'
  have differentiable : DifferentiableAt ℝ (fun y => (δ y)⁻¹^2) (x₀ : V) :=
    (((smooth.differentiable (by simp)) _).inv nonzero).pow 2
  unfold partialDeriv
  rw [(canonical_domain_chartGramOnE_eventually hδ U hU a x₀ i j).fderiv_eq,
    fderiv_mul_const differentiable,_root_.smul_apply,smul_eq_mul]

/-- Coordinate inverse relation for the actual inverse Gram matrix. -/
theorem canonical_domain_gram_inverse (a x₀ : U) (m l : Fin (Module.finrank ℝ V)) :
    ∑ k : Fin (Module.finrank ℝ V),⟪chartModelBasis V m,chartModelBasis V k⟫*
        chartInvGramMatrix (I := 𝓘(ℝ,V))
          (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a
          ((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)) k l=
      (δ x₀)^2*(if m=l then 1 else 0) := by
  have hx₁ : (((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V) : U) : V)=x₀ :=
    opens_model_extChartAt_symm_apply U a x₀.2
  have base : (extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)∈
      (trivializationAt V (TangentSpace 𝓘(ℝ,V)) a).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet,TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    simp
  have product := chartGramMatrix_mul_chartInvGramMatrix (I := 𝓘(ℝ,V))
    (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a base
  have entry := congrFun (congrFun product m) l
  rw [Matrix.mul_apply,Matrix.one_apply] at entry
  have nonzero : δ x₀≠0 := ((hU x₀).mp x₀.2).ne'
  have rewritten : ∀ k : Fin (Module.finrank ℝ V),
      chartGramMatrix (I := 𝓘(ℝ,V))
          (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a
          ((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)) m k*
        chartInvGramMatrix (I := 𝓘(ℝ,V))
          (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a
          ((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)) k l=
      (δ x₀)⁻¹^2*(⟪chartModelBasis V m,chartModelBasis V k⟫*
        chartInvGramMatrix (I := 𝓘(ℝ,V))
          (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a
          ((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)) k l) := by
    intro k
    rw [canonical_domain_chartGramMatrix,hx₁]
    ring
  rw [Finset.sum_congr rfl (fun k _ => rewritten k),← Finset.mul_sum] at entry
  have scale : (δ x₀)^2*((δ x₀)⁻¹^2)=1 := by field_simp
  calc _ = (δ x₀)^2*((δ x₀)⁻¹^2*∑ k : Fin (Module.finrank ℝ V),
        ⟪chartModelBasis V m,chartModelBasis V k⟫*chartInvGramMatrix (I := 𝓘(ℝ,V))
          (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a
          ((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)) k l) := by
          rw [← mul_assoc,scale,one_mul]
    _ = _ := by rw [entry]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Pure index bookkeeping for a Christoffel-type contraction. -/
theorem christoffel_index_swap {n : ℕ} (A : Fin n → Fin n → ℝ) (Q : Fin n → ℝ) (B : Fin n → ℝ)
    (c : ℝ) :
    ∑ k : Fin n,(c*∑ l : Fin n,A k l*Q l)*B k=c*∑ l : Fin n,(∑ k : Fin n,B k*A k l)*Q l := by
  have left : ∑ k : Fin n,(c*∑ l : Fin n,A k l*Q l)*B k=
      ∑ k : Fin n,∑ l : Fin n,c*(A k l*Q l)*B k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum,Finset.sum_mul]
  have right : c*∑ l : Fin n,(∑ k : Fin n,B k*A k l)*Q l=
      ∑ l : Fin n,∑ k : Fin n,c*(B k*A k l*Q l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_mul,Finset.mul_sum]
  rw [left,right,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem christoffel_contraction_swap {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (v w B : Fin n → ℝ) :
    ∑ k : Fin n,(∑ i : Fin n,∑ j : Fin n,Γ i j k*v i*w j)*B k=
      ∑ i : Fin n,∑ j : Fin n,v i*w j*∑ k : Fin n,Γ i j k*B k := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem christoffel_double_sum_identity {n : ℕ} (v w Db Bm : Fin n → ℝ)
    (Bij : Fin n → Fin n → ℝ) (c DBm : ℝ) :
    ∑ i : Fin n,∑ j : Fin n,v i*w j*(c*(Bm j*Db i+Bm i*Db j-Bij i j*DBm))=
      c*((∑ i : Fin n,v i*Db i)*(∑ j : Fin n,w j*Bm j)+
        (∑ j : Fin n,w j*Db j)*(∑ i : Fin n,v i*Bm i)-
        (∑ i : Fin n,∑ j : Fin n,v i*w j*Bij i j)*DBm) := by
  have p1 : (∑ i : Fin n,v i*Db i)*(∑ j : Fin n,w j*Bm j)=
      ∑ i : Fin n,∑ j : Fin n,v i*Db i*(w j*Bm j) := Finset.sum_mul_sum _ _ _ _
  have p2 : (∑ j : Fin n,w j*Db j)*(∑ i : Fin n,v i*Bm i)=
      ∑ i : Fin n,∑ j : Fin n,v i*Bm i*(w j*Db j) := by
    rw [mul_comm]
    exact Finset.sum_mul_sum _ _ _ _
  have p3 : (∑ i : Fin n,∑ j : Fin n,v i*w j*Bij i j)*DBm=
      ∑ i : Fin n,∑ j : Fin n,v i*w j*Bij i j*DBm := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  rw [p1,p2,p3,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual Christoffel contraction of the conformal domain metric. -/
theorem canonical_domain_christoffel_contraction (a x₀ : U) (v w : V) :
    chartChristoffelContraction (I := 𝓘(ℝ,V))
        (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a v w (x₀ : V)=
      -(1/δ x₀)•(fderiv ℝ δ x₀ v•w+fderiv ℝ δ x₀ w•v-
        ⟪v,w⟫•(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ δ x₀)) := by
  have smooth : ContDiff ℝ ∞ δ := contMDiff_iff_contDiff.mp hδ
  have nonzero : δ x₀≠0 := ((hU x₀).mp x₀.2).ne'
  have hDδ : HasFDerivAt δ (fderiv ℝ δ x₀) (x₀ : V) :=
    ((smooth.differentiable (by simp)) _).hasFDerivAt
  have hpow := (hasDerivAt_inv nonzero).pow 2
  have hφ : HasFDerivAt (fun y => (δ y)⁻¹^2)
      (((2:ℕ)*(δ x₀)⁻¹^(2-1)*(-((δ x₀)^2)⁻¹))•fderiv ℝ δ x₀) (x₀ : V) :=
    hpow.comp_hasFDerivAt (x₀ : V) hDδ
  have Dvalue (x : V) : fderiv ℝ (fun y => (δ y)⁻¹^2) (x₀ : V) x=
      (-2*((δ x₀)^3)⁻¹)*fderiv ℝ δ x₀ x := by
    rw [hφ.fderiv,_root_.smul_apply,smul_eq_mul]
    congr 1
    have e : (δ x₀)^3=δ x₀*(δ x₀)^2 := by ring
    rw [e,mul_inv]
    norm_num
    ring
  apply InnerProductSpace.ext_inner_right_basis (chartModelBasis V)
  intro m
  -- The left side tested against a basis vector.
  rw [chartChristoffelContraction_def,sum_inner]
  simp_rw [real_inner_smul_left]
  rw [christoffel_contraction_swap]
  have lowered (i j : Fin (Module.finrank ℝ V)) :
      ∑ k : Fin (Module.finrank ℝ V),chartChristoffel (I := 𝓘(ℝ,V))
          (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a i j k (x₀ : V)*
        ⟪chartModelBasis V k,chartModelBasis V m⟫=
      (1/2*(δ x₀)^2)*(⟪chartModelBasis V m,chartModelBasis V j⟫*
          fderiv ℝ (fun y => (δ y)⁻¹^2) (x₀ : V) (chartModelBasis V i)+
        ⟪chartModelBasis V m,chartModelBasis V i⟫*
          fderiv ℝ (fun y => (δ y)⁻¹^2) (x₀ : V) (chartModelBasis V j)-
        ⟪chartModelBasis V i,chartModelBasis V j⟫*
          fderiv ℝ (fun y => (δ y)⁻¹^2) (x₀ : V) (chartModelBasis V m)) := by
    simp_rw [chartChristoffel_def,canonical_domain_partialDeriv hδ U hU a x₀]
    erw [christoffel_index_swap (A := fun k l => chartInvGramMatrix (I := 𝓘(ℝ,V))
      (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) a
      ((extChartAt 𝓘(ℝ,V) a).symm (x₀ : V)) k l)]
    simp_rw [real_inner_comm (chartModelBasis V m)]
    have inv := canonical_domain_gram_inverse hδ U hU a x₀ m
    simp_rw [inv]
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true]
    ring
  simp_rw [lowered]
  rw [christoffel_double_sum_identity]
  -- Expansions in the model basis.
  set b := chartModelBasis V
  have expand (x : V) : x=∑ i,b.repr x i•b i := (b.sum_repr x).symm
  have Dsum (L : V →L[ℝ] ℝ) (x : V) : ∑ i,b.repr x i*L (b i)=L x := by
    have h : L x=L (∑ i,b.repr x i•b i) := by rw [← expand x]
    rw [h,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
  have innerSum (x : V) : ∑ j,b.repr x j*⟪b m,b j⟫=⟪b m,x⟫ := by
    have h : ⟪b m,x⟫=⟪b m,∑ j,b.repr x j•b j⟫ := by rw [← expand x]
    rw [h,inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right]
  have innerLeft (y : V) : ⟪v,y⟫=∑ i,b.repr v i*⟪b i,y⟫ := by
    have h : ⟪v,y⟫=⟪∑ i,b.repr v i•b i,y⟫ := by rw [← expand v]
    rw [h,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
  have innerRight (i : Fin (Module.finrank ℝ V)) :
      ⟪b i,w⟫=∑ j,b.repr w j*⟪b i,b j⟫ := by
    have h : ⟪b i,w⟫=⟪b i,∑ j,b.repr w j•b j⟫ := by rw [← expand w]
    rw [h,inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right]
  have innerDouble : ∑ i,∑ j,b.repr v i*b.repr w j*⟪b i,b j⟫=⟪v,w⟫ := by
    rw [innerLeft w]
    apply Finset.sum_congr rfl
    intro i _
    rw [innerRight i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [chartCoord_def]
  rw [Dsum,Dsum,innerSum,innerSum,innerDouble]
  -- The right side tested against the same basis vector.
  have gradient : ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ δ x₀),b m⟫=fderiv ℝ δ x₀ (b m) :=
    InnerProductSpace.toDual_symm_apply
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,gradient,Dvalue,Dvalue,Dvalue]
  rw [real_inner_comm (b m) w,real_inner_comm (b m) v]
  field_simp
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.opens_model_extChartAt_symm_apply
#print axioms TwoAxisHelicoid.opens_model_chartBasisVecFiber
#print axioms TwoAxisHelicoid.canonical_domain_chartGramMatrix
#print axioms TwoAxisHelicoid.canonical_domain_partialDeriv
#print axioms TwoAxisHelicoid.canonical_domain_gram_inverse
#print axioms TwoAxisHelicoid.canonical_domain_christoffel_contraction
