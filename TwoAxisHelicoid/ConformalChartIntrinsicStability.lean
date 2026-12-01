import TwoAxisHelicoid.ConformalDomainStability
import TwoAxisHelicoid.EuclideanMorreyIntrinsicGeometry
import TwoAxisHelicoid.EuclideanChartNormalEnergy
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.InducedVolume
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.BilinearTrace

/-!
Intrinsic Jacobi stability from planar Jacobi stability for a harmonic,
Euclidean conformal, regular map `u : ℂ → ℝ³` on an open planar set `N`.

For the induced metric `g = u^* ⟪·,·⟫` the canonical volume is the
Euclidean area density `|∂₁u|²` times Lebesgue measure, the Dirichlet
integrand is conformally invariant, and the potential `-2K_g` times
`|∂₁u|²` is the coordinate Jacobi density of the actual unit normal.
Hence the intrinsic Jacobi form of every compactly supported smooth test
on `N` is exactly the planar quadratic form of its zero extension, and
planar stability on `N` gives intrinsic stability.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold Bundle InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

/-- A Euclidean conformal real-linear map scales the real inner product
of `ℂ` by `‖L 1‖²`. -/
theorem conformal_linear_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : ℂ →L[ℝ] F) (orth : ⟪L 1,L I⟫=0) (equal : ‖L 1‖=‖L I‖) (v w : ℂ) :
    ⟪L v,L w⟫=‖L 1‖^2*⟪v,w⟫ := by
  have orth' : ⟪L I,L 1⟫=0 := by
    rw [real_inner_comm]
    exact orth
  have sq1 : ⟪L 1,L 1⟫=‖L 1‖^2 := real_inner_self_eq_norm_sq _
  have sqI : ⟪L I,L I⟫=‖L 1‖^2 := by rw [real_inner_self_eq_norm_sq,equal]
  rw [real_linear_complex_expansion L v,real_linear_complex_expansion L w]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    orth,orth',sq1,sqI]
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- Trace invariance in a conformal planar inner product: for an
orthonormal basis of `c⟪·,·⟫`, `c` times the frame sum of `‖L ·‖²` is
`‖L 1‖² + ‖L I‖²`. -/
theorem conformal_frame_norm_sq_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {c : ℝ} (hc : 0<c) (hG : ∀ v w : ℂ,G v w=c*⟪v,w⟫)
    (b : Module.Basis (Fin 2) ℝ ℂ) (hb : ∀ i j,G (b i) (b j)=if i=j then 1 else 0)
    (L : ℂ →L[ℝ] F) :
    c*∑ i,‖L (b i)‖^2=‖L 1‖^2+‖L I‖^2 := by
  set s : ℝ := Real.sqrt c
  have hsne : s≠0 := ne_of_gt (Real.sqrt_pos.2 hc)
  have hss : s*s=c := Real.mul_self_sqrt hc.le
  let b' : Module.Basis (Fin 2) ℝ ℂ := b.unitsSMul (fun _ => Units.mk0 s hsne)
  have hb' (i : Fin 2) : b' i=s • b i := by
    rw [Module.Basis.unitsSMul_apply]
    rfl
  have hon : Orthonormal ℝ b' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hb' i,hb' j,real_inner_smul_left,real_inner_smul_right]
    have h' : G (b i) (b j)=if i=j then 1 else 0 := hb i j
    rw [hG] at h'
    calc s*(s*⟪b i,b j⟫)=c*⟪b i,b j⟫ := by rw [← hss]; ring
      _=_ := h'
  let f : OrthonormalBasis (Fin 2) ℝ ℂ := b'.toOrthonormalBasis hon
  have hf (i : Fin 2) : f i=s • b i := by
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact hb' i
  let Bm : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := (innerₗ F).compl₁₂ L.toLinearMap L.toLinearMap
  have hkey := OrthonormalBasis.sum_bilinear_diag_eq Complex.orthonormalBasisOneI f Bm
  have hL : (∑ i : Fin 2,Bm (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI i))=
      ‖L 1‖^2+‖L I‖^2 := by
    simp only [Fin.sum_univ_two,Complex.coe_orthonormalBasisOneI,Bm,LinearMap.compl₁₂_apply,
      ContinuousLinearMap.coe_coe,innerₗ_apply_apply,real_inner_self_eq_norm_sq,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  have hR : (∑ j : Fin 2,Bm (f j) (f j))=c*∑ i,‖L (b i)‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hf j]
    change ⟪L (s • b j),L (s • b j)⟫=c*‖L (b j)‖^2
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,← hss]
    ring
  rw [hL,hR] at hkey
  exact hkey.symm

/-- If `c⟪G,v⟫ = D v` for all `v`, then `c²⟪G,G⟫ = (D 1)² + (D I)²`. -/
theorem complex_pairing_sq {c : ℝ} {G : ℂ} (D : ℂ →L[ℝ] ℝ) (pair : ∀ v : ℂ,c*⟪G,v⟫=D v) :
    c*(c*⟪G,G⟫)=(D 1)^2+(D I)^2 := by
  have e1 : ⟪G,(1:ℂ)⟫=G.re := by
    rw [Complex.inner]
    simp
  have eI : ⟪G,I⟫=G.im := by
    rw [Complex.inner]
    simp
  have eG : ⟪G,G⟫=G.re^2+G.im^2 := by
    rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [eG,← pair 1,← pair I,e1,eI]
  ring

/-- For a conformal metric `g = c⟪·,·⟫` at a point, `c` times the squared
intrinsic gradient is the planar squared gradient. -/
theorem conformal_normGradSq {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (f : M → ℝ) (q : M)
    {c : ℝ} (hG : ∀ v w : ℂ,g.inner q v w=c*⟪v,w⟫) (D : ℂ →L[ℝ] ℝ)
    (hdf : ∀ v : ℂ,mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f q v=D v) :
    c*normGradSqFun g f q=(D 1)^2+(D I)^2 := by
  have self : normGradSqFun g f q=c*@inner ℝ ℂ _ (gradFun g f q) (gradFun g f q) :=
    (normGradSqFun_def g f q).trans (hG _ _)
  rw [self]
  exact complex_pairing_sq D
    (fun v => (hG _ v).symm.trans ((inner_gradFun g f q v).trans (hdf v)))

/-- The Euclidean area density of a conformal map is `‖∂₁u‖²`. -/
theorem conformal_area_density {u : ℂ → EuclideanSpace ℝ (Fin 3)} {z : ℂ}
    (conformal : ⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖) :
    riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u z=
      ‖fderiv ℝ u z 1‖^2 := by
  obtain ⟨orth,equal⟩ := conformal
  simp only [riemannianAreaDensity,tangentTwoJacobian,mfderiv_eq_fderiv]
  change Real.sqrt (⟪fderiv ℝ u z 1,fderiv ℝ u z 1⟫*⟪fderiv ℝ u z I,fderiv ℝ u z I⟫-
    ⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫^2)=_
  rw [orth,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← equal]
  rw [show ‖fderiv ℝ u z 1‖^2*‖fderiv ℝ u z 1‖^2-(0:ℝ)^2=(‖fderiv ℝ u z 1‖^2)^2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- At a point of an open regular harmonic conformal chart, the Gaussian
potential `-2K` of the induced metric is the squared second fundamental
form, and its product with `‖∂₁u‖²` is the coordinate Jacobi density. -/
theorem conformal_chart_gaussian_density (N : TopologicalSpace.Opens ℂ)
    {u : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z)) (q : N) :
    euclideanSecondFormNormSq (euclideanChartMetric N u smooth regular) (fun p : N => u p) q=
        -2*surfaceGaussianCurvature (euclideanChartMetric N u smooth regular) q ∧
      (-2*surfaceGaussianCurvature (euclideanChartMetric N u smooth regular) q)*
        ‖fderiv ℝ u q 1‖^2=jacobiPotentialDensity (surfaceCartesianEquiv ∘ u) q := by
  set g := euclideanChartMetric N u smooth regular
  let X := surfaceCartesianEquiv ∘ u
  have data (z : ℂ) (hz : z∈N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz) (conformal z hz)
  have analytic (z : ℂ) (hz : z∈N) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((data z hz).1 j)
  have back : coordinateToEuclidean ∘ X=u := by
    funext w
    exact surfaceEuclidean_toCartesian (u w)
  have derivative (z : ℂ) (hz : z∈N) :
      fderiv ℝ u z=coordinateToEuclidean.comp (fderiv ℝ X z) := by
    rw [←back]
    exact (coordinateToEuclidean.hasFDerivAt.comp z
      (analytic z hz).differentiableAt.hasFDerivAt).fderiv
  have regularX (z : ℂ) (hz : z∈N) : Function.Injective (fderiv ℝ X z) := by
    intro a b hab
    apply regular z hz
    rw [derivative z hz,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hab]
  have normalData (z : ℂ) (hz : z∈N) : ContDiffAt ℝ ∞ (euclideanMorreyNormal u) z ∧
      inner ℝ (euclideanMorreyNormal u z) (euclideanMorreyNormal u z)=1 ∧
      ∀ v : ℂ,inner ℝ (euclideanMorreyNormal u z) (fderiv ℝ u z v)=0 := by
    obtain ⟨smoothN,_,_,_,_,unit,perp1,perpI⟩ :=
      harmonicChartNormal_data (analytic z hz) (data z hz).2 (regularX z hz)
    refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z smoothN.contDiffAt,?_,?_⟩
    · exact (coordinate_euclidean_inner _ _).trans unit
    · intro v
      rw [derivative z hz]
      change inner ℝ (coordinateToEuclidean (harmonicChartNormal X z))
        (coordinateToEuclidean (fderiv ℝ X z v))=0
      rw [coordinate_euclidean_inner,real_linear_complex_expansion (fderiv ℝ X z) v]
      change harmonicChartNormal X z ⬝ᵥ (fderiv ℝ X z) 1=0 at perp1
      change harmonicChartNormal X z ⬝ᵥ (fderiv ℝ X z) I=0 at perpI
      simp only [dotProduct_add,dotProduct_smul,perp1,perpI,smul_zero,add_zero]
  have smoothNormal : ContDiffOn ℝ ∞ (euclideanMorreyNormal u) N :=
    fun z hz => (normalData z hz).1.contDiffWithinAt
  have energy : (∑ i : Fin 2,‖fderiv ℝ (euclideanMorreyNormal u) q
      (surfaceMetricOrthonormalBasis g q i)‖^2)=
      euclideanSecondFormNormSq g (fun p : N => u p) q :=
    euclidean_chart_normal_energy_secondForm N u (euclideanMorreyNormal u) smooth smoothNormal
      regular (fun z hz => (normalData z hz).2.1) (fun z hz => (normalData z hz).2.2) q
  have metric (z : N) (v w : ℂ) :
      euclideanMetric.inner (u z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) u z v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) u z w)=g.inner z v w := by
    change _=euclideanMetric.inner (u z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => u p) z v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => u p) z w)
    rw [mfderiv_restrict_open]
    rfl
  obtain ⟨orth,equal⟩ := conformal q q.property
  have hconf : DiskMapConformalAt (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u q := by
    simp only [DiskMapConformalAt,diskMapPartial,mfderiv_eq_fderiv]
    exact ⟨orth,(by rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,equal] :
      ⟪fderiv ℝ u q 1,fderiv ℝ u q 1⟫=⟪fderiv ℝ u q I,fderiv ℝ u q I⟫)⟩
  have htension : diskMapTension (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u q=0 :=
    (euclidean_disk_tension_eq_laplacian (harmonic q q.property).1).trans
      (harmonic q q.property).2.self_of_nhds
  have sumZero := sum_secondFundamentalForm_orthonormal_eq_zero_WS N g euclideanMetric u
    (euclidean_chart_restriction_smooth N u smooth) metric q hconf htension
    (surfaceMetricOrthonormalBasis g q) (surfaceMetricOrthonormalBasis_inner g q)
  have mean : secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => u p) q
        (normalFrame g q 1) (normalFrame g q 1)+
      secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => u p) q
        (normalFrame g q I) (normalFrame g q I)=0 := by
    simpa only [Fin.sum_univ_two,surfaceMetricOrthonormalBasis_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using sumZero
  have potential := euclidean_minimal_secondForm_potential g
    (euclidean_chart_restriction_smooth N u smooth) (fun _ _ _ => rfl) q mean
  refine ⟨potential,?_⟩
  have positive : 0<‖fderiv ℝ u q 1‖^2 := by
    apply pow_pos
    apply norm_pos_iff.mpr
    intro zero
    exact one_ne_zero (regular q q.property (zero.trans (map_zero (fderiv ℝ u q)).symm))
  have hG (v w : ℂ) : g.inner q v w=‖fderiv ℝ u q 1‖^2*⟪v,w⟫ :=
    (euclideanChartMetric_inner N u smooth regular q v w).trans
      (conformal_linear_inner (fderiv ℝ u q) orth equal v w)
  have frame := conformal_frame_norm_sq_sum (g.inner q) positive hG
    (surfaceMetricOrthonormalBasis g q) (surfaceMetricOrthonormalBasis_inner g q)
    (fderiv ℝ (euclideanMorreyNormal u) q)
  obtain ⟨smoothNq,_,_,_,_,_,_,_⟩ :=
    harmonicChartNormal_data (analytic q q.property) (data q q.property).2 (regularX q q.property)
  have derivN : fderiv ℝ (euclideanMorreyNormal u) q=
      coordinateToEuclidean.comp (fderiv ℝ (harmonicChartNormal X) q) :=
    (coordinateToEuclidean.hasFDerivAt.comp (q:ℂ) smoothNq.differentiableAt.hasFDerivAt).fderiv
  have squared (v : ℂ) : ‖fderiv ℝ (euclideanMorreyNormal u) q v‖^2=
      fderiv ℝ (harmonicChartNormal X) q v ⬝ᵥ fderiv ℝ (harmonicChartNormal X) q v := by
    rw [derivN,ContinuousLinearMap.comp_apply,←real_inner_self_eq_norm_sq,
      coordinate_euclidean_inner]
  calc (-2*surfaceGaussianCurvature g q)*‖fderiv ℝ u q 1‖^2
      =‖fderiv ℝ u q 1‖^2*∑ i : Fin 2,‖fderiv ℝ (euclideanMorreyNormal u) q
          (surfaceMetricOrthonormalBasis g q i)‖^2 := by
        rw [← potential,← energy,mul_comm]
    _=‖fderiv ℝ (euclideanMorreyNormal u) q 1‖^2+‖fderiv ℝ (euclideanMorreyNormal u) q I‖^2 :=
        frame
    _=jacobiPotentialDensity X q := by
        rw [squared,squared]
        rfl

/-- Planar Jacobi stability of a harmonic, Euclidean conformal, regular
map on an open planar set gives intrinsic Jacobi stability of its induced
metric, with the Gaussian potential. Tests are extended by zero; the
canonical volume, gradient and potential are all identified. -/
theorem conformal_chart_intrinsic_stability (N : TopologicalSpace.Opens ℂ)
    {u : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ u N)
    (harmonic : ∀ z∈N,HarmonicAt u z)
    (conformal : ∀ z∈N,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ u z))
    (planar : ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport (scalarComplexLift v)⊆N →
      0≤planarQuadraticEnergy
        (fun p => jacobiPotentialDensity (surfaceCartesianEquiv ∘ u) (planeComplex p)) v)
    {φ : N → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric N u smooth regular)
      (fun x => -2*surfaceGaussianCurvature (euclideanChartMetric N u smooth regular) x) φ := by
  set g := euclideanChartMetric N u smooth regular
  let X := surfaceCartesianEquiv ∘ u
  -- The zero extension of the test.
  let F : ℂ → ℝ := (Subtype.val : N → ℂ).extend φ 0
  have smoothF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.mp (ContMDiff.extend_zero compactφ smoothφ)
  have compactF : HasCompactSupport F := compactφ.extend_zero continuous_subtype_val
  have supportF : tsupport F⊆N :=
    (compactφ.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have restrictF (x : N) : F x=φ x := Subtype.val_injective.extend_apply φ 0 x
  have derivF (x : N) (w : ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) φ x w=fderiv ℝ F x w := by
    have h : φ=fun p : N => F p := funext fun p => (restrictF p).symm
    rw [h,mfderiv_restrict_open,mfderiv_eq_fderiv]
    rfl
  -- The planar test.
  let v : ℝ × ℝ → ℝ := F ∘ Complex.equivRealProdCLM.symm
  have smoothV : ContDiff ℝ ∞ v := smoothF.comp Complex.equivRealProdCLM.symm.contDiff
  have compactV : HasCompactSupport v :=
    compactF.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have lift : scalarComplexLift v=F := by
    funext z
    change F (Complex.equivRealProdCLM.symm (z.re,z.im))=F z
    congr 1
  have stablePlanar := planar v smoothV compactV (by rw [lift]; exact supportF)
  -- Pointwise identification of the intrinsic integrand.
  let E : ℂ → ℝ := fun z => planePartial 1 F z^2+planePartial I F z^2-
    jacobiPotentialDensity X z*F z^2
  have pointwise (x : N) : riemannianAreaDensity euclideanMetric u x*
      (normGradSqFun g φ x-(-2*surfaceGaussianCurvature g x)*φ x^2)=E x := by
    have hG (a b : ℂ) : g.inner x a b=‖fderiv ℝ u x 1‖^2*⟪a,b⟫ :=
      (euclideanChartMetric_inner N u smooth regular x a b).trans
        (conformal_linear_inner (fderiv ℝ u x) (conformal x x.property).1
          (conformal x x.property).2 a b)
    have grad := conformal_normGradSq g φ x hG (fderiv ℝ F x) (derivF x)
    have pot : (-2*surfaceGaussianCurvature g x)*‖fderiv ℝ u x 1‖^2=jacobiPotentialDensity X x :=
      (conformal_chart_gaussian_density N smooth harmonic conformal regular x).2
    rw [conformal_area_density (conformal x x.property)]
    change ‖fderiv ℝ u x 1‖^2*(normGradSqFun g φ x-(-2*surfaceGaussianCurvature g x)*φ x^2)=
      (fderiv ℝ F x 1)^2+(fderiv ℝ F x I)^2-jacobiPotentialDensity X x*F x^2
    rw [restrictF x]
    linear_combination grad-pot*φ x^2
  -- The canonical volume and the planar integral.
  have densityContinuous : Continuous (fun x : N =>
      riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u x) :=
    (continuousOn_riemannianAreaDensity _ N.isOpen
      (smooth.contMDiffOn.of_le (by simp))).comp_continuous continuous_subtype_val
      (fun x => x.property)
  have measurableDensity : Measurable (fun x : N => ENNReal.ofReal
      (riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u x)) :=
    ENNReal.measurable_ofReal.comp densityContinuous.measurable
  have volumeEq : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) g=
      (Measure.comap (Subtype.val : N → ℂ) (MeasureTheory.volume : Measure ℂ)).withDensity
        (fun z => ENNReal.ofReal
          (riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u z)) :=
    riemannianVolumeMeasure_induced_complex_open N euclideanMetric u
      (euclidean_chart_restriction_smooth N u smooth)
      (euclidean_chart_restriction_regular N u regular)
  have embedding : MeasurableEmbedding (Subtype.val : N → ℂ) :=
    N.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel N)
  have outside (z : ℂ) (hz : z∉tsupport F) : E z=0 := by
    have germ := notMem_tsupport_iff_eventuallyEq.mp hz
    have zeroValue : F z=0 := germ.self_of_nhds
    have zeroDerivative : fderiv ℝ F z=0 := by simpa using germ.fderiv_eq
    simp only [E,planePartial,zeroValue,zeroDerivative,_root_.zero_apply,
      zero_pow (by decide : 2≠0),zero_add,mul_zero,sub_zero]
  have energyEq : intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) φ=
      ∫ z,E z := by
    calc intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) φ
        =∫ x,normGradSqFun g φ x-(-2*surfaceGaussianCurvature g x)*φ x^2
          ∂((Measure.comap (Subtype.val : N → ℂ) (MeasureTheory.volume : Measure ℂ)).withDensity
            (fun z => ENNReal.ofReal
              (riemannianAreaDensity (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) u z))) := by
          unfold intrinsicJacobiEnergy
          rw [volumeEq]
      _=∫ x : N,E x ∂(Measure.comap (Subtype.val : N → ℂ) (MeasureTheory.volume : Measure ℂ)) := by
          rw [integral_withDensity_eq_integral_toReal_smul measurableDensity
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          apply integral_congr_ae
          filter_upwards with x
          rw [ENNReal.toReal_ofReal (riemannianAreaDensity_nonneg _ _ _),smul_eq_mul]
          exact pointwise x
      _=∫ z,E z := by
          rw [← embedding.integral_map,embedding.map_comap]
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hz
          apply outside z
          intro member
          exact hz ⟨⟨z,supportF member⟩,rfl⟩
  have derivativeF (z : ℂ) : fderiv ℝ F z=
      (fderiv ℝ v (z.re,z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap := by
    rw [← lift]
    exact (((smoothV.differentiable (by simp)) (z.re,z.im)).hasFDerivAt.comp z
      Complex.equivRealProdCLM.hasFDerivAt).fderiv
  let P := fun p : ℝ × ℝ => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-
    jacobiPotentialDensity X (planeComplex p)*v p^2
  have energyPoint (z : ℂ) : E z=P (Complex.measurableEquivRealProd z) := by
    have first : planePartial 1 F z=fderiv ℝ v (z.re,z.im) (1,0) := by
      change fderiv ℝ F z 1=_
      rw [derivativeF,ContinuousLinearMap.comp_apply]
      rfl
    have second : planePartial I F z=fderiv ℝ v (z.re,z.im) (0,1) := by
      change fderiv ℝ F z I=_
      rw [derivativeF,ContinuousLinearMap.comp_apply]
      rfl
    have value : F z=v (z.re,z.im) := by
      rw [← lift]
      rfl
    have point : planeComplex (z.re,z.im)=z := by
      simp only [planeComplex,mul_comm I,Complex.re_add_im]
    simp only [E,P,first,second,value,point,Complex.measurableEquivRealProd_apply]
  have integralEnergy : (∫ z,E z)=planarQuadraticEnergy
      (fun p => jacobiPotentialDensity X (planeComplex p)) v := by
    simp_rw [energyPoint]
    exact Complex.volume_preserving_equiv_real_prod.integral_comp' P
  rw [energyEq,integralEnergy]
  exact stablePlanar

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.conformal_linear_inner
#print axioms TwoAxisHelicoid.conformal_frame_norm_sq_sum
#print axioms TwoAxisHelicoid.complex_pairing_sq
#print axioms TwoAxisHelicoid.conformal_normGradSq
#print axioms TwoAxisHelicoid.conformal_area_density
#print axioms TwoAxisHelicoid.conformal_chart_gaussian_density
#print axioms TwoAxisHelicoid.conformal_chart_intrinsic_stability
