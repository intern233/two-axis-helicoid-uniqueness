import TwoAxisHelicoid.PaperHelicoidTubeTheorem
import TwoAxisHelicoid.PaperWeierstrassLemma
import TwoAxisHelicoid.PaperTorusCurveQuadratic
import TwoAxisHelicoid.PaperTorusHomologyArfBasis
import TwoAxisHelicoid.PaperClassCompactCap
import TwoAxisHelicoid.PaperIntrinsicTorusSpin
import TwoAxisHelicoid.PaperFullNormalForm
import TwoAxisHelicoid.PaperGeometricNormalFormRigidity
import TwoAxisHelicoid.PaperPuncturedSpinLineClassification
import TwoAxisHelicoid.PaperPuncturedSmoothSpinExtension
import TwoAxisHelicoid.PaperProposition45
import TwoAxisHelicoid.PaperRhombicMarkingUniqueness
import TwoAxisHelicoid.PaperNegativeRhombicMarking
import TwoAxisHelicoid.PaperSpinOriginalHolomorphicSections
import TwoAxisHelicoid.PaperCompactifiedSchwarz
import TwoAxisHelicoid.PaperActualMarkedAxes
import TwoAxisHelicoid.PaperActualRhombicExistence
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type checks for the newly aligned geometric and
singular-homology statements (with rigid universe-parameter bijection and
`!isUnsafe` checks). These checks do not assert that Theorem 1.2 or the
general-Riemann-surface spin statements have been completed. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Topology Set Metric InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate
universe u

private def expectedUnitTube : Prop :=
  paperUnitTube.source={q | |q.2|<1} ∧
  paperUnitTube.target={x | infDist x (helicoidSurface 1)<1} ∧
  (∀ q,paperUnitTube q=helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1) ∧
  ContDiff ℝ ∞ paperUnitTube ∧
  (∀ x∈paperUnitTube.target,ContDiffAt ℝ ∞ paperUnitTube.symm x) ∧
  ∀ q : (ℝ × ℝ) × ℝ,|q.2|<1 →
    infDist (helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1) (helicoidSurface 1)=|q.2|

private def expectedProjectionGeometry : Prop :=
  (∀ x∈paperUnitTube.target,
    paperUnitTube.symm x=(paperTubeProjection x,paperSignedDistance x) ∧
    (∀ y∈helicoidSurface 1,dist x y=infDist x (helicoidSurface 1) ↔
      y=helicoidMap 1 (paperTubeProjection x)) ∧
    gradient paperSignedDistance x=helicoidNormal 1 (paperTubeProjection x) ∧
    (∀ v : E3,fderiv ℝ paperTubeProjection x v=0 ↔
      ∃ c : ℝ,v=c • helicoidNormal 1 (paperTubeProjection x)) ∧
    ‖fderiv ℝ (gradient paperSignedDistance) x‖≤1/(1-|paperSignedDistance x|)) ∧
  ∀ b : ℝ × ℝ,‖helicoidActualShapeOperator b‖=1/(helicoidQ b.1)^2 ∧
    ‖helicoidActualShapeOperator b‖≤1

private def expectedAllSignedPitchTubes : Prop :=
  ∀ {p : ℝ},p≠0 → ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) E3,
    e.source={q | |q.2|< |p|} ∧
    e.target={x | infDist x (helicoidSurface p)< |p|} ∧
    (∀ q,e q=helicoidMap p q.1+q.2 • helicoidNormal p q.1) ∧
    ContDiff ℝ ∞ e ∧ (∀ x∈e.target,ContDiffAt ℝ ∞ e.symm x) ∧
    ∀ q : (ℝ × ℝ) × ℝ,|q.2|< |p| →
      infDist (helicoidMap p q.1+q.2 • helicoidNormal p q.1) (helicoidSurface p)=|q.2|

private def expectedOppositeAtlas : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {F : Y → E3} {N : Y → GaussUnitSphere}
    {S : ChartedSpace ℂ Y},IsImmersionComplexStructure F (fun y => N y) S →
    IsImmersionComplexStructure F (fun y => -(N y : E3)) (paperConjugateAtlas S) ∧
      ∀ y,(∀ N' : GaussUnitSphere,(N' : E3)= -(N y : E3) →
        sphereGauss N'=sphereGaussOpposite (sphereGauss (N y))) ∧
        ∀ v,paperHeightDifferentialAmbient (-(N y : E3)) v=
          conj (paperHeightDifferentialAmbient (N y) v)

private def expectedVerticalGaussHeight : Prop :=
  ∀ (θ : ℝ) (N N' : GaussUnitSphere),
    (N' : E3)=gaussVerticalRotation (Complex.exp (Complex.I*(θ:ℂ))) N → ∀ x : E3,
    sphereGauss N'=sphereGaussUnitMul (Complex.exp (Complex.I*(θ:ℂ))) (sphereGauss N) ∧
      (paperHeightDifferentialAmbient N').comp
        (fderiv ℝ (gaussVerticalRotation (Complex.exp (Complex.I*(θ:ℂ)))) x)=
          paperHeightDifferentialAmbient N

private def expectedHorizontalGaussHeight : Prop :=
  ∀ N N' : GaussUnitSphere,(N' : E3)=gaussHorizontalRotation N → ∀ x : E3,
    sphereGauss N'=sphereGaussInverse (sphereGauss N) ∧
      (paperHeightDifferentialAmbient N').comp (fderiv ℝ gaussHorizontalRotation x)=
        -paperHeightDifferentialAmbient N

private def expectedActualH1 : Type :=
  ∀ L : PeriodPair,torusSingularH1 L ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)

private def expectedActualArfBasis : Prop :=
  ∀ (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    (B : Module.Basis (Fin 2) (ZMod 2) (torusSingularH1 L)),
    torusHomologySpinArf L χ= -1 ↔
      torusHomologySpinQuadratic L χ (B 0)=1 ∧ torusHomologySpinQuadratic L χ (B 1)=1

private def expectedSmoothCompactCap : Prop :=
  ∀ {M Q : Set E3},InClassC M → IsCompact Q →
    ∃ (r : ℝ) (F : PeriodTorus certifiedPeriodPair → E3)
      (cs : ChartedSpace (ℝ×ℝ) (PeriodTorus certifiedPeriodPair)),letI:=cs
      0<r ∧ Q⊆Metric.ball 0 r ∧
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (PeriodTorus certifiedPeriodPair) ∧
      IsClosedEmbedding F ∧ ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) ∞ F ∧
      (∀ x,Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) F x)) ∧
      IsCompact (range F) ∧
      range F ∩ Metric.ball 0 r=M ∩ Metric.ball 0 r ∧
      ∃ φ : OnePoint M ≃ₜ range F,
        (∀ x : M,x.1∈Metric.ball 0 r → (φ (x : OnePoint M)).1=x.1) ∧
        Nonempty (PeriodTorus certifiedPeriodPair ≃ₜ range F)

private def expectedActualSpinSectionParity : Prop :=
  ∀ (L : PeriodPair) (E : PeriodTorus L → Type u)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
    (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ),
    actualSpinArf L E μ hμ hbase hhom hsurj=
      (-1:ℝ)^(Module.finrank ℂ (actualSpinH0 L E μ hμ hbase hhom hsurj))

private def expectedActualSpinWinding : Prop :=
  ∀ (L : PeriodPair) (E : PeriodTorus L → Type u)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
    (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (ν : L.lattice)
    (hperiod : ∀ t,γ (t+1)=γ t+ν.1) (hregular : ∀ t,deriv γ t≠0)
    (u : OrientationCircle → PeriodTorus L),IsEmbedding u →
    (∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle)) →
    ∀ (w : C(unitInterval,Circle)) (hw : w 1=w 0),
    HasClosedSpinDirectionLift L E μ (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) w →
    actualSpinQuadratic L E μ hμ hbase hhom hsurj (torusLoopHomologyClass L
      (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod))=
        (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
          (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ hperiod hregular) hw) : ZMod 2)+1

private def expectedFullCertifiedNormalForm (M : Set E3) (κ : ℝ) : Prop :=
  κ≠0 ∧ ∃ (N : E3 → E3) (S : ChartedSpace ℂ M), ContinuousOn N M ∧
    ∃ unit : ∀ x∈M,‖N x‖=1, IsComplexStructureOf M N S ∧
    letI:=S
    ∃ X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M,
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm ∧
      (∀ q,(X q : E3)=κ • paperX0 q) ∧ (X onePt : E3)=0 ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),(X (torusPoint z hz) : E3)=scaledModelGlobal κ z) ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),
        sphereGauss (unitNormalValue N unit (X (torusPoint z hz)))=sphereModelGauss z) ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),∀ v : ℂ,
        paperHeightDifferentialAmbient (N (X (torusPoint z hz)))
          (fderiv ℝ (scaledModelGlobal κ) z v)=(κ:ℂ)*dh0 z*v) ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),∀ v : ℂ,∀ j : Fin 3,
        paperCoordinateHodgeForm (N (X (torusPoint z hz)))
          (fderiv ℝ (scaledModelGlobal κ) z v) j=(κ:ℂ)*paperPhi0 z j*v) ∧
      (∀ q : PeriodTorus certifiedPeriodPair,∀ γ : Path q q,(∀ s,γ s≠0) →
        (∃ f : C(unitInterval,ℂ),periodTorusProjection certifiedPeriodPair ∘ f=γ) ∧
        ∀ f : C(unitInterval,ℂ),periodTorusProjection certifiedPeriodPair ∘ f=γ → ∀ j : Fin 3,
          (scaledModelComplexPrimitive κ j (f 1)-scaledModelComplexPrimitive κ j (f 0)).re=0) ∧
      (∀ z∉certifiedPeriodPair.lattice,
        scaledModelGlobal κ (conj z)=
          coordinateToEuclidean ![scaledModelGlobal κ z 0,-scaledModelGlobal κ z 1,-scaledModelGlobal κ z 2] ∧
        scaledModelGlobal κ (-conj z)=
          coordinateToEuclidean ![-scaledModelGlobal κ z 0,-scaledModelGlobal κ z 1,scaledModelGlobal κ z 2] ∧
        scaledModelGlobal κ (-z)=
          coordinateToEuclidean ![-scaledModelGlobal κ z 0,scaledModelGlobal κ z 1,-scaledModelGlobal κ z 2]) ∧
      (scaledModelGlobal κ '' modelRealParameters=x1Axis ∧
        scaledModelGlobal κ '' modelImaginaryParameters=x3Axis) ∧
      (∀ z∉certifiedPeriodPair.lattice,
        Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) ∧
        ∀ p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z,
          scaledModelGlobal κ z=coordinateToEuclidean
            (fun j => (p.integral (fun w => (κ:ℂ)*paperPhi0 w j)).re)) ∧
      (∀ z w : ℂ,w∈certifiedPeriodPair.lattice →
        ∀ p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ z (z+w),
          ∀ j,(p.integral (fun w => (κ:ℂ)*paperPhi0 w j)).re=0) ∧
      ∃ T : ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
        ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) ∧
        ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M,
          ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Xbar ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Xbar.symm ∧
          Xbar 0=OnePoint.infty ∧ ∀ q,Xbar q.1=((X q : M) : OnePoint M)

private def expectedFullNormalFormTheorem : Prop :=
  ∀ {M : Set E3} {p : ℝ},InStandardPosition M p →
    0<t0 ∧ a0∈Ioo (0:ℝ) 1 ∧
      certifiedPeriodPair.weierstrassP a0=((Real.pi/t0:ℝ):ℂ)-thetaZeta t0 1 ∧
      ∃ κ : ℝ,expectedFullCertifiedNormalForm M κ

private def expectedPuncturedSpinExtension : Prop :=
  ∀ (L : PeriodPair) (E : PuncturedPeriodTorus L → Type u)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L),Continuous μ →
    (∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1) →
    (∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).1.2)=
        a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2)) →
    Function.Surjective μ →
    ∃! χ : L.lattice →+ ZMod 2,
      ∃ G : PuncturedMultiplierLine L χ ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b : PuncturedPeriodTorus L,
          ∃ g : (analyticMultiplierBundleCore L χ).Fiber b.1 ≃ₗ[ℂ] E b,
            ∀ v,G ⟨⟨b.1,v⟩,b.2⟩=⟨b,g v⟩) ∧
        ∀ v,(μ (G v)).1=multiplierSpinCotangentMap L χ v.1

private def expectedSmoothPuncturedSpinExtension : Prop :=
  ∀ (L : PeriodPair) (E : PuncturedPeriodTorus L → Type u)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L),
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (fun v => (μ v).1) →
    (∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1) →
    (∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).1.2)=
        a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2)) →
    Function.Surjective μ →
    ∃! χ : L.lattice →+ ZMod 2,
      ∃ G : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : PuncturedMultiplierFiber L χ b ≃ₗ[ℂ] E b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
        (∀ v,(μ (G v)).1=multiplierSpinCotangentMap L χ (puncturedMultiplierTotalHomeomorph L χ v).1) ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm

private def expectedGeometricNormalFormRigidity : Prop :=
  ∀ {M : Set E3}
    (_hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (_hS : IsComplexStructureOf M N S)
    (_normal : ContinuousOn N M) (_unit : ∀ x∈M,‖N x‖=1)
    {t a c : ℝ} (ht : 0<t) (_ha : a∈Ioo (0:ℝ) 1) (_hc : c≠0) (m : ℤ),
    letI:=S
    ∀ X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → Fin 3 → ℝ,
    (∀ z,∀ hz : z∉(rhombicPeriodPair t ht).lattice,
      WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩:E3)=Xg z) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (-z)=![-Xg z 0,Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (conj z)=![Xg z 0,-Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)=
        Complex.I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-
          (((Real.pi/t:ℝ):ℂ)-thetaZeta t 1))*v) →
    (rhombicPeriodPair t ht).weierstrassP (a:ℂ)=(((Real.pi/t:ℝ):ℂ)-thetaZeta t 1) →
    (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z)))=thetaGauss t a m z) →
    Xg 1=0 →
    m=1 ∧ t=t0 ∧ a=a0 ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,Xg z=c • X0global z) ∧
      M=(fun x : E3 => c • x) '' paperM0

private def expectedFullProposition45 : Prop :=
  ∀ {M H ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3},
    IsEmbeddedMinimalPuncturedTorus M →
    IsLineWithDirection ℓ₁ v₁ → IsLineWithDirection ℓ₂ v₂ →
    ⟪v₁,v₂⟫=0 → ℓ₁⊆M → ℓ₂⊆M → IsHelicoid H → DistTendsToZero M H →
    HasC1GraphEnd M H ∧
      ((IsHelicoidWithAxis H ℓ₁ ∧ IsHelicoidRuling H ℓ₂) ∨
       (IsHelicoidWithAxis H ℓ₂ ∧ IsHelicoidRuling H ℓ₁)) ∧ InClassC M

private def expectedRhombicMarkingUniqueness : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (E : Y) (R : Y → Y) {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (J : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (J' : Y ≃ₜ PeriodTorus (rhombicPeriodPair s hs)),
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J' → J E=0 → J' E=0 →
    (∀ x,J (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (J x)) →
    (∀ x,J' (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem hs hz) (J' x)) →
    s=t ∧ (HEq (fun x => J' x) (fun x => J x) ∨ HEq (fun x => J' x) (fun x => -J x))

private def expectedNegativeRhombicMarking : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (E : Y) (R Q : Y → Y) {t : ℝ} (ht : 0<t)
    (J : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht)),
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm → J E=0 →
    (∀ x,J (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (J x)) →
    (∀ x,J (Q x)= -periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (J x)) →
    ∃ Jminus : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht),
      (∀ x,Jminus x= -J x) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Jminus ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Jminus.symm ∧ Jminus E=0 ∧
      (∀ x,Jminus (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (Jminus x)) ∧
      (∀ x,Jminus (Q x)= -periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (Jminus x))

private def expectedOriginalAtlasSpinParity : Prop :=
  ∀ (L : PeriodPair) (E : PeriodTorus L → Type u)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ)
    (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 •
        (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ),
    actualSpinArf L E μ hμ.continuous hbase hhom hsurj=
      (-1:ℝ)^(Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E))

private def expectedCompactifiedSchwarz : Prop :=
  ∀ {M : Set E3} (_hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (_hS : IsComplexStructureOf M N S)
    (_normal : ContinuousOn N M) (_unit : ∀ x∈M,‖N x‖=1)
    (_horizontal : x1Axis⊆M) (_vertical : x3Axis⊆M),
    letI:=S
    ∀ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∃ f g : M ≃ₜ M,
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      let F:=f.onePointCongr
      let G:=g.onePointCongr
      AntiholomorphicInSurfaceCharts F ∧ AntiholomorphicInSurfaceCharts G ∧
      Function.Involutive F ∧ Function.Involutive G ∧
      F OnePoint.infty=OnePoint.infty ∧ G OnePoint.infty=OnePoint.infty ∧
      (∀ q,F (G q)=G (F q)) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ G) ∧ Function.Involutive (F ∘ G) ∧
      (∀ q,F q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈x1Axis) ∧
      (∀ q,G q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈x3Axis)

private def expectedActualMarkedAxes : Prop :=
  ∀ {M : Set E3} (h0 : (0:E3)∈M) (f g : M ≃ₜ M),
    (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) →
    (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) →
    ∀ {t : ℝ} (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht)),
    J OnePoint.infty=0 →
    (∀ q,J (f.onePointCongr q)=rhombicHorizontalReflection ht (J q)) →
    (∀ q,J (g.onePointCongr q)=rhombicVerticalReflection ht (J q)) →
    (∀ q,J (g.onePointCongr (f.onePointCongr q))= -J q) ∧
      J ((⟨0,h0⟩:M):OnePoint M)=periodTorusProjection (rhombicPeriodPair t ht) 1 ∧
      J '' ((OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈x1Axis})=
        (range fun r : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (r:ℂ))\{0} ∧
      J '' ((OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈x3Axis})=
        (range fun r : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (Complex.I*r))\{0}

private def expectedActualRhombicExistence : Prop :=
  ∀ {M : Set E3} (_hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (_hS : IsComplexStructureOf M N S)
    (_normal : ContinuousOn N M) (_unit : ∀ x∈M,‖N x‖=1)
    (_horizontal : x1Axis⊆M) (_vertical : x3Axis⊆M),
    letI:=S
    ∀ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∃ (t : ℝ) (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
      (f g : M ≃ₜ M),
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm ∧
      J OnePoint.infty=0 ∧
      (∀ x,J (f.onePointCongr x)=rhombicHorizontalReflection ht (J x)) ∧
      (∀ x,J (g.onePointCongr x)=rhombicVerticalReflection ht (J x))

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_deflem_4_1_part1, ``expectedUnitTube),
      (`TwoAxisHelicoid.Paper.paper_deflem_4_1_part2, ``expectedProjectionGeometry),
      (`TwoAxisHelicoid.Paper.paper_deflem_4_1_part3, ``expectedAllSignedPitchTubes),
      (`TwoAxisHelicoid.Paper.paper_lemma_2_5_part2, ``expectedOppositeAtlas),
      (`TwoAxisHelicoid.Paper.paper_lemma_2_5_vertical, ``expectedVerticalGaussHeight),
      (`TwoAxisHelicoid.Paper.paper_lemma_2_5_horizontal, ``expectedHorizontalGaussHeight),
      (`TwoAxisHelicoid.Paper.torusSingularH1Equiv, ``expectedActualH1),
      (`TwoAxisHelicoid.Paper.torusHomologySpinArf_basis, ``expectedActualArfBasis),
      (`TwoAxisHelicoid.Paper.classC_smooth_compact_cap, ``expectedSmoothCompactCap),
      (`TwoAxisHelicoid.Paper.actualSpinArf_eq_holomorphic_sections, ``expectedActualSpinSectionParity),
      (`TwoAxisHelicoid.Paper.actualSpinQuadratic_winding, ``expectedActualSpinWinding),
      (`TwoAxisHelicoid.Paper.paper_definition_theorem_6_8, ``expectedFullNormalFormTheorem),
      (`TwoAxisHelicoid.Paper.punctured_spin_line_model_unique, ``expectedPuncturedSpinExtension),
      (`TwoAxisHelicoid.Paper.punctured_smooth_spin_extension_unique, ``expectedSmoothPuncturedSpinExtension),
      (`TwoAxisHelicoid.Paper.paper_geometric_normal_form_rigidity, ``expectedGeometricNormalFormRigidity),
      (`TwoAxisHelicoid.Paper.paper_proposition_4_5, ``expectedFullProposition45),
      (`TwoAxisHelicoid.Paper.paper_rhombic_marking_uniqueness, ``expectedRhombicMarkingUniqueness),
      (`TwoAxisHelicoid.Paper.paper_negative_rhombic_marking, ``expectedNegativeRhombicMarking),
      (`TwoAxisHelicoid.Paper.actualSpinArf_eq_original_holomorphic_sections, ``expectedOriginalAtlasSpinParity),
      (`TwoAxisHelicoid.Paper.paper_definition_lemma_5_1, ``expectedCompactifiedSchwarz),
      (`TwoAxisHelicoid.Paper.paper_actual_marked_axes, ``expectedActualMarkedAxes),
      (`TwoAxisHelicoid.Paper.paper_actual_rhombic_marking_exists, ``expectedActualRhombicExistence)] do
    let some info := env.find? proof | throwError "ALIGNMENT_STATEMENT_MISSING: {proof}"
    if info.isUnsafe then throwError "ALIGNMENT_STATEMENT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "ALIGNMENT_EXPECTED_TYPE_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "ALIGNMENT_STATEMENT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "ALIGNMENT_STATEMENT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "ALIGNMENT_STATEMENT_WRONG_TYPE: {proof}; expected the complete explicit type"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "ALIGNMENT_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ALIGNMENT_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "FINAL_ALIGNMENT_TYPES_CHECKED"
