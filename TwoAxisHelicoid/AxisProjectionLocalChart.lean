import TwoAxisHelicoid.AnalyticEmbeddedDefiningEquation
import TwoAxisHelicoid.SimilaritySymmetry

/-! A straight axis has a genuine local reflection chart obtained from two
actual Cartesian coordinates. This does not use any end theorem. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function
open scoped Topology ContDiff ComplexConjugate

/-- A prescribed nonconstant tangent coordinate can be included in a
nonsingular Cartesian projection. -/
theorem regular_immersion_prescribed_coordinate_minor
    (D : ℂ →L[ℝ] (Fin 3 → ℝ)) (injective : Injective D)
    (regular : ∃ v : ℂ, D v 0≠0) :
    ∃ j : Fin 3, j≠0 ∧ D 1 0*D I j-D 1 j*D I 0≠0 := by
  by_contra no
  push Not at no
  let w : ℂ := ⟨-D I 0,D 1 0⟩
  have killed : D w=0 := by
    rw [real_linear_complex_expansion D w]
    ext j
    change (-D I 0)*D 1 j+D 1 0*D I j=0
    by_cases jz : j=0
    · subst j; ring
    · linear_combination no j jz
  have zero : w=0 := injective (killed.trans D.map_zero.symm)
  have az : D 1 0=0 := congrArg Complex.im zero
  have bz : D I 0=0 := by
    have h := congrArg Complex.re zero
    change -D I 0=0 at h
    exact neg_eq_zero.mp h
  obtain ⟨v,hv⟩ := regular
  apply hv
  rw [real_linear_complex_expansion D v]
  change v.re*D 1 0+v.im*D I 0=0
  rw [az,bz]
  ring

/-- The velocity of the ambient straight line belongs to the actual
surface tangent plane. The intrinsic line derivative is constructed from
the embedded analytic inverse. -/
theorem embedded_line_tangent {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (embedded : IsEmbedding X)
    (e : OpenPartialHomeomorph M ℂ) {p : M} (source : p∈e.source)
    (analytic : AnalyticAt ℝ (X ∘ e.symm) (e p))
    (regular : Injective (fderiv ℝ (X ∘ e.symm) (e p)))
    (P V : Fin 3 → ℝ) (line : ∀ t : ℝ, P+t • V∈range X)
    {t : ℝ} (point : X p=P+t • V) :
    ∃ v : ℂ, fderiv ℝ (X ∘ e.symm) (e p) v=V := by
  obtain ⟨τ,analyticτ,atPoint,inverse⟩ :=
    embedded_surface_local_analytic_inverse embedded e source analytic regular
  let A : ℝ → Fin 3 → ℝ := fun r => P+r • V
  have analyticA : AnalyticAt ℝ A t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have atBase : A t=X p := point.symm
  have along : Tendsto A (𝓝 t) (𝓝[range X] (X p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨atBase ▸ analyticA.continuousAt.tendsto,
      Eventually.of_forall line⟩
  let σ := τ ∘ A
  have analyticσ : AnalyticAt ℝ σ t :=
    (show AnalyticAt ℝ τ (A t) by rwa [atBase]).comp analyticA
  have base : σ t=e p := by change τ (A t)=_; rw [atBase,atPoint]
  have lifted : (X ∘ e.symm) ∘ σ =ᶠ[𝓝 t] A := along.eventually inverse
  have derivative : HasFDerivAt (X ∘ e.symm)
      (fderiv ℝ (X ∘ e.symm) (e p)) (σ t) := by
    rw [base]
    exact analytic.differentiableAt.hasFDerivAt
  have lineDerivative : HasDerivAt A V t := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [A,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,id_eq] using
      ((hasDerivAt_id t).mul_const (V j)).const_add (P j)
  have composite := derivative.comp_hasDerivAt t analyticσ.differentiableAt.hasDerivAt
  exact ⟨deriv σ t,(composite.congr_of_eventuallyEq lifted.symm).unique lineDerivative⟩

/-- At any finite point of an actual axis the spatial half-turn has
the literal reflection form in an actual surface chart. The chart
coordinates are the axial position and one transverse Cartesian position. -/
theorem embedded_axis_projection_reflection_chart {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (embedded : IsEmbedding X)
    (d : OpenPartialHomeomorph M ℂ) {p : M} (source : p∈d.source)
    (analytic : AnalyticAt ℝ (X ∘ d.symm) (d p))
    (regular : Injective (fderiv ℝ (X ∘ d.symm) (d p)))
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range X)
    {t : ℝ} (point : X p=![t,0,0])
    (f : M → M) (move : ∀ q, X (f q)=halfTurnX (X q)) :
    ∃ (j : Fin 3) (e : OpenPartialHomeomorph M ℂ), j≠0 ∧
      p∈e.source ∧ e p=0 ∧
      (∀ q∈e.source, (e q).re=X q 0-t ∧ (e q).im=X q j) ∧
      ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q) := by
  obtain ⟨v,velocity⟩ := embedded_line_tangent embedded d source analytic regular
    0 ![1,0,0] (fun r => by simpa using axis r) (t := t) (by simpa using point)
  obtain ⟨j,jne,minor⟩ := regular_immersion_prescribed_coordinate_minor
    (fderiv ℝ (X ∘ d.symm) (d p)) regular ⟨v,by rw [velocity]; norm_num⟩
  let Y := X ∘ d.symm
  let P := spatialGraphProjection 0 j
  let G := fun z : ℂ => P (Y z)-(t : ℂ)
  let D := P.comp (fderiv ℝ Y (d p))
  have smooth : ContDiffAt ℝ ω G (d p) :=
    (P.contDiff.contDiffAt.comp _ analytic.contDiffAt).sub contDiffAt_const
  have diff : HasFDerivAt G D (d p) :=
    (P.hasFDerivAt.comp _ analytic.differentiableAt.hasFDerivAt).sub_const _
  have injD : Injective D := spatialGraphProjection_injective _ _ _ minor
  let D' := (LinearEquiv.ofBijective D.toLinearMap
    ⟨injD,LinearMap.injective_iff_surjective.mp injD⟩).toContinuousLinearEquiv
  have diff' : HasFDerivAt G (D' : ℂ →L[ℝ] ℂ) (d p) := diff
  let a := smooth.toOpenPartialHomeomorph G diff' (by simp)
  let e := d.trans a
  have present : p∈e.source := ⟨source,smooth.mem_toOpenPartialHomeomorph_source diff' (by simp)⟩
  have formula (q : M) (hq : q∈e.source) : e q=P (X q)-(t : ℂ) := by
    change P (X (d.symm (d q)))-(t : ℂ)=_
    rw [d.left_inv hq.1]
  have coordinates (q : M) (hq : q∈e.source) :
      (e q).re=X q 0-t ∧ (e q).im=X q j := by
    rw [formula q hq]
    exact ⟨rfl,by simp only [sub_im,ofReal_im,sub_zero]; rfl⟩
  refine ⟨j,e,jne,present,?_,coordinates,?_⟩
  · apply Complex.ext
    · rw [(coordinates p present).1,point]
      simp
    · rw [(coordinates p present).2,point]
      fin_cases j <;> simp_all
  · intro q hq fq
    apply Complex.ext
    · rw [(coordinates (f q) fq).1,move,conj_re,(coordinates q hq).1]
      rfl
    · rw [(coordinates (f q) fq).2,move,conj_im,(coordinates q hq).2]
      fin_cases j <;> simp_all [halfTurnX]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.regular_immersion_prescribed_coordinate_minor
#print axioms TwoAxisHelicoid.embedded_line_tangent
#print axioms TwoAxisHelicoid.embedded_axis_projection_reflection_chart
