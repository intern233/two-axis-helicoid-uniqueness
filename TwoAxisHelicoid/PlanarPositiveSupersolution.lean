import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TwoAxisHelicoid.ConformalDomainMorrey
import TwoAxisHelicoid.PlanarEnergyStability
import TwoAxisHelicoid.CoordinateAreaHessian
import TwoAxisHelicoid.EndCorrectionDecay

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Topology Complex
open scoped ContDiff Topology

/-- A function smooth on an open set and vanishing off a closed subset of
that set is smooth everywhere. -/
theorem contDiff_of_contDiffOn_of_zero_off {f : ℂ → ℝ} {N K : Set ℂ}
    (openN : IsOpen N) (closedK : IsClosed K) (sub : K ⊆ N) (smooth : ContDiffOn ℝ ∞ f N)
    (zero : ∀ z ∉ K,f z=0) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z∈N
  · exact smooth.contDiffAt (openN.mem_nhds hz)
  · have germ : f =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [closedK.isOpen_compl.mem_nhds (fun h => hz (sub h))] with y hy
      exact zero y hy
    exact contDiffAt_const.congr_of_eventuallyEq germ

/-- The continuous version of `contDiff_of_contDiffOn_of_zero_off`. -/
theorem continuous_of_continuousOn_of_zero_off {f : ℂ → ℝ} {N K : Set ℂ}
    (openN : IsOpen N) (closedK : IsClosed K) (sub : K ⊆ N) (cont : ContinuousOn f N)
    (zero : ∀ z ∉ K,f z=0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z∈N
  · exact cont.continuousAt (openN.mem_nhds hz)
  · have germ : f =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [closedK.isOpen_compl.mem_nhds (fun h => hz (sub h))] with y hy
      exact zero y hy
    exact continuousAt_const.congr germ.symm

/-- A function supported in a compact set and continuous on an open
neighbourhood of it is integrable. -/
theorem integrable_of_continuousOn_of_zero_off {f : ℂ → ℝ} {N K : Set ℂ}
    (openN : IsOpen N) (compactK : IsCompact K) (sub : K ⊆ N) (cont : ContinuousOn f N)
    (zero : ∀ z ∉ K,f z=0) : Integrable f :=
  (continuous_of_continuousOn_of_zero_off openN compactK.isClosed sub cont zero
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro compactK zero)

/-- The integral of a directional derivative of a smooth compactly
supported planar function vanishes. (Same statement as
`TwoAxisHelicoid.plane_compact_derivative_integral_zero` in
`TwoAxisHelicoid/PlaneWeakIntegrationByParts.lean`, which is outside the built
library; reproved here from Mathlib's integration by parts.) -/
theorem planar_compact_directional_derivative_integral_zero {φ : ℂ → ℝ}
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) (d : ℂ) :
    (∫ z,fderiv ℝ φ z d)=0 := by
  have cont : Continuous (fun z => fderiv ℝ φ z d) :=
    (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1:ℝ)) (g := φ) (v := d) (by simp)
    (by simpa using cont.integrable_of_hasCompactSupport (compact.fderiv_apply ℝ d))
    (by simpa using smooth.continuous.integrable_of_hasCompactSupport compact)
    (fun _ _ => differentiableAt_const _) (fun z _ => smooth.differentiable (by simp) z)

/-- A classical supersolution of `Δw+Pw ≤ 0` on an open planar set is a
weak supersolution against nonnegative tests supported in that set. -/
theorem planar_weak_supersolution {N : Set ℂ} (openN : IsOpen N) {P w : ℂ → ℝ}
    (continuousP : ContinuousOn P N) (smoothW : ContDiffOn ℝ ∞ w N)
    (supersolution : ∀ z∈N,Laplacian.laplacian w z+P z*w z≤0)
    {η : ℂ → ℝ} (smoothη : ContDiff ℝ ∞ η) (compactη : HasCompactSupport η)
    (supportη : tsupport η ⊆ N) (nonnegativeη : ∀ z,0≤η z) :
    0≤∫ z,fderiv ℝ w z 1*fderiv ℝ η z 1+fderiv ℝ w z I*fderiv ℝ η z I-P z*w z*η z := by
  have derivW := ((contDiffOn_infty_iff_fderiv_of_isOpen openN).mp smoothW).2
  have partialW (d : ℂ) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ w y d) N :=
    derivW.clm_apply contDiffOn_const
  have secondW (d : ℂ) : ContinuousOn (fun y => fderiv ℝ (fun y => fderiv ℝ w y d) y d) N :=
    ((partialW d).continuousOn_fderiv_of_isOpen openN (by simp)).clm_apply continuousOn_const
  have derivη (d : ℂ) : Continuous (fun y => fderiv ℝ η y d) :=
    (smoothη.continuous_fderiv (by simp)).clm_apply continuous_const
  have zeroη (z : ℂ) (hz : z∉tsupport η) : η z=0 := image_eq_zero_of_notMem_tsupport hz
  have zeroDη (z : ℂ) (hz : z∉tsupport η) : fderiv ℝ η z=0 := by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq
  have first (d : ℂ) : Integrable (fun z => fderiv ℝ η z d*fderiv ℝ w z d) :=
    integrable_of_continuousOn_of_zero_off openN compactη supportη
      ((derivη d).continuousOn.mul (partialW d).continuousOn)
      (fun z hz => by simp [zeroDη z hz])
  have second (d : ℂ) : Integrable
      (fun z => η z*fderiv ℝ (fun y => fderiv ℝ w y d) z d) :=
    integrable_of_continuousOn_of_zero_off openN compactη supportη
      (smoothη.continuous.continuousOn.mul (secondW d)) (fun z hz => by simp [zeroη z hz])
  have potential : Integrable (fun z => P z*w z*η z) :=
    integrable_of_continuousOn_of_zero_off openN compactη supportη
      ((continuousP.mul smoothW.continuousOn).mul smoothη.continuous.continuousOn)
      (fun z hz => by simp [zeroη z hz])
  have parts (d : ℂ) : (∫ z,fderiv ℝ η z d*fderiv ℝ w z d)+
      ∫ z,η z*fderiv ℝ (fun y => fderiv ℝ w y d) z d=0 := by
    let A : ℂ → ℝ := fun z => η z*fderiv ℝ w z d
    have smoothA : ContDiff ℝ ∞ A :=
      contDiff_of_contDiffOn_of_zero_off openN (isClosed_tsupport η) supportη
        (smoothη.contDiffOn.mul (partialW d)) (fun z hz => by simp [A,zeroη z hz])
    have compactA : HasCompactSupport A := compactη.mul_right
    have derivA (z : ℂ) : fderiv ℝ A z d=
        fderiv ℝ η z d*fderiv ℝ w z d+η z*fderiv ℝ (fun y => fderiv ℝ w y d) z d := by
      by_cases hz : z∈N
      · have hD : DifferentiableAt ℝ (fun y => fderiv ℝ w y d) z :=
          ((partialW d).contDiffAt (openN.mem_nhds hz)).differentiableAt (by simp)
        have hη : DifferentiableAt ℝ η z := smoothη.differentiable (by simp) z
        have key : HasFDerivAt A (η z • fderiv ℝ (fun y => fderiv ℝ w y d) z+
            fderiv ℝ w z d • fderiv ℝ η z) z := hη.hasFDerivAt.mul hD.hasFDerivAt
        rw [key.fderiv]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
        ring
      · have hz' : z∉tsupport η := fun h => hz (supportη h)
        have germ := notMem_tsupport_iff_eventuallyEq.mp hz'
        have germA : A =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
          filter_upwards [germ] with y hy
          simp only [A]
          rw [hy]
          simp
        have zeroA : fderiv ℝ A z=0 := by simpa using germA.fderiv_eq
        rw [zeroA,zeroDη z hz',zeroη z hz']
        simp
    have zero := planar_compact_directional_derivative_integral_zero smoothA compactA d
    rw [←integral_add (first d) (second d)]
    rw [←zero]
    apply integral_congr_ae
    filter_upwards with z
    exact (derivA z).symm
  have laplace (z : ℂ) : η z*fderiv ℝ (fun y => fderiv ℝ w y 1) z 1+
      η z*fderiv ℝ (fun y => fderiv ℝ w y I) z I+P z*w z*η z≤0 := by
    by_cases hz : z∈N
    · have smooth2 : ContDiffAt ℝ 2 w z :=
        (smoothW.contDiffAt (openN.mem_nhds hz)).of_le (by simp)
      have identity := laplacian_eq_planeSecondPartial smooth2
      unfold planeSecondPartial at identity
      have product := mul_nonpos_of_nonneg_of_nonpos (nonnegativeη z) (supersolution z hz)
      rw [identity] at product
      linarith
    · have hz' : z∉tsupport η := fun h => hz (supportη h)
      simp [zeroη z hz']
  have negative : (∫ z,η z*fderiv ℝ (fun y => fderiv ℝ w y 1) z 1)+
      (∫ z,η z*fderiv ℝ (fun y => fderiv ℝ w y I) z I)+∫ z,P z*w z*η z≤0 := by
    have sumSecond : Integrable (fun z => η z*fderiv ℝ (fun y => fderiv ℝ w y 1) z 1+
        η z*fderiv ℝ (fun y => fderiv ℝ w y I) z I) := (second 1).add (second I)
    rw [←integral_add (second 1) (second I),←integral_add sumSecond potential]
    exact integral_nonpos laplace
  have split : (∫ z,fderiv ℝ w z 1*fderiv ℝ η z 1+fderiv ℝ w z I*fderiv ℝ η z I-P z*w z*η z)=
      (∫ z,fderiv ℝ η z 1*fderiv ℝ w z 1)+(∫ z,fderiv ℝ η z I*fderiv ℝ w z I)-
        ∫ z,P z*w z*η z := by
    have sumFirst : Integrable (fun z => fderiv ℝ η z 1*fderiv ℝ w z 1+
        fderiv ℝ η z I*fderiv ℝ w z I) := (first 1).add (first I)
    rw [←integral_add (first 1) (first I),←integral_sub sumFirst potential]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [split]
  linarith [parts 1,parts I]

/-- Barta's argument in the plane: a positive classical supersolution of
`Δw+Pw ≤ 0` on an open set makes the planar Jacobi form nonnegative on
every test supported in that set. -/
theorem planar_positive_supersolution_stable {N : Set ℂ} (openN : IsOpen N) {P w : ℂ → ℝ}
    (continuousP : ContinuousOn P N) (smoothW : ContDiffOn ℝ ∞ w N)
    (positiveW : ∀ z∈N,0< w z)
    (supersolution : ∀ z∈N,Laplacian.laplacian w z+P z*w z≤0)
    {F : ℂ → ℝ} (smoothF : ContDiff ℝ ∞ F) (compactF : HasCompactSupport F)
    (supportF : tsupport F ⊆ N) :
    0≤∫ z,(fderiv ℝ F z 1)^2+(fderiv ℝ F z I)^2-P z*F z^2 := by
  let ψ : ℂ → ℝ := fun z => F z*(w z)⁻¹
  have zeroF (z : ℂ) (hz : z∉tsupport F) : F z=0 := image_eq_zero_of_notMem_tsupport hz
  have zeroψ (z : ℂ) (hz : z∉tsupport F) : ψ z=0 := by simp [ψ,zeroF z hz]
  have smoothOnψ : ContDiffOn ℝ ∞ ψ N :=
    smoothF.contDiffOn.mul (smoothW.inv fun z hz => (positiveW z hz).ne')
  have smoothψ : ContDiff ℝ ∞ ψ :=
    contDiff_of_contDiffOn_of_zero_off openN (isClosed_tsupport F) supportF smoothOnψ zeroψ
  let η : ℂ → ℝ := fun z => w z*(ψ z*ψ z)
  have zeroη (z : ℂ) (hz : z∉tsupport F) : η z=0 := by simp [η,zeroψ z hz]
  have smoothη : ContDiff ℝ ∞ η :=
    contDiff_of_contDiffOn_of_zero_off openN (isClosed_tsupport F) supportF
      (smoothW.mul (smoothOnψ.mul smoothOnψ)) zeroη
  have compactη : HasCompactSupport η := HasCompactSupport.intro compactF zeroη
  have supportη : tsupport η ⊆ N := by
    refine (closure_minimal ?_ (isClosed_tsupport F)).trans supportF
    intro z hz
    by_contra outside
    exact hz (zeroη z outside)
  have nonnegativeη (z : ℂ) : 0≤η z := by
    by_cases hz : z∈N
    · exact mul_nonneg (positiveW z hz).le (mul_self_nonneg _)
    · rw [zeroη z (fun h => hz (supportF h))]
  have weak := planar_weak_supersolution openN continuousP smoothW supersolution smoothη
    compactη supportη nonnegativeη
  have zeroDψ (z : ℂ) (hz : z∉tsupport F) : fderiv ℝ ψ z=0 := by
    have germ : ψ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hz] with y hy
      exact zeroψ y hy
    simpa using germ.fderiv_eq
  have zeroDη (z : ℂ) (hz : z∉tsupport F) : fderiv ℝ η z=0 := by
    have germ : η =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hz] with y hy
      exact zeroη y hy
    simpa using germ.fderiv_eq
  have pointwise (z : ℂ) : (fderiv ℝ F z 1)^2+(fderiv ℝ F z I)^2-P z*F z^2=
      w z^2*((fderiv ℝ ψ z 1)^2+(fderiv ℝ ψ z I)^2)+
        (fderiv ℝ w z 1*fderiv ℝ η z 1+fderiv ℝ w z I*fderiv ℝ η z I-P z*w z*η z) := by
    by_cases hz : z∈N
    · have hw : DifferentiableAt ℝ w z :=
        (smoothW.contDiffAt (openN.mem_nhds hz)).differentiableAt (by simp)
      have hψ : DifferentiableAt ℝ ψ z := smoothψ.differentiable (by simp) z
      have germ : F =ᶠ[𝓝 z] fun y => w y*ψ y := by
        filter_upwards [openN.mem_nhds hz] with y hy
        have nonzero := (positiveW y hy).ne'
        simp only [ψ]
        field_simp
      have dF : fderiv ℝ F z=w z • fderiv ℝ ψ z+ψ z • fderiv ℝ w z := by
        rw [germ.fderiv_eq]
        exact (hw.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
      have dη : fderiv ℝ η z=
          w z • (ψ z • fderiv ℝ ψ z+ψ z • fderiv ℝ ψ z)+(ψ z*ψ z) • fderiv ℝ w z :=
        (hw.hasFDerivAt.mul (hψ.hasFDerivAt.mul hψ.hasFDerivAt)).fderiv
      have value : F z=w z*ψ z := germ.self_of_nhds
      rw [dF,dη,value]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      ring
    · have outside : z∉tsupport F := fun h => hz (supportF h)
      have zeroDF : fderiv ℝ F z=0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp outside).fderiv_eq
      rw [zeroDF,zeroDψ z outside,zeroDη z outside,zeroF z outside,zeroη z outside]
      simp
  have energy : Integrable (fun z => w z^2*((fderiv ℝ ψ z 1)^2+(fderiv ℝ ψ z I)^2)) := by
    have derivψ (d : ℂ) : Continuous (fun y => fderiv ℝ ψ y d) :=
      (smoothψ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integrable_of_continuousOn_of_zero_off openN compactF supportF
      ((smoothW.continuousOn.pow 2).mul
        (((derivψ 1).pow 2).add ((derivψ I).pow 2)).continuousOn)
      (fun z hz => by simp [zeroDψ z hz])
  have rest : Integrable
      (fun z => fderiv ℝ w z 1*fderiv ℝ η z 1+fderiv ℝ w z I*fderiv ℝ η z I-P z*w z*η z) := by
    have derivW := ((contDiffOn_infty_iff_fderiv_of_isOpen openN).mp smoothW).2
    have partialW (d : ℂ) : ContinuousOn (fun y => fderiv ℝ w y d) N :=
      (derivW.clm_apply contDiffOn_const).continuousOn
    have derivη (d : ℂ) : Continuous (fun y => fderiv ℝ η y d) :=
      (smoothη.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integrable_of_continuousOn_of_zero_off openN compactF supportF
      ((((partialW 1).mul (derivη 1).continuousOn).add
        ((partialW I).mul (derivη I).continuousOn)).sub
        ((continuousP.mul smoothW.continuousOn).mul smoothη.continuous.continuousOn))
      (fun z hz => by simp [zeroDη z hz,zeroη z hz])
  calc (0:ℝ)≤(∫ z,w z^2*((fderiv ℝ ψ z 1)^2+(fderiv ℝ ψ z I)^2))+
        ∫ z,fderiv ℝ w z 1*fderiv ℝ η z 1+fderiv ℝ w z I*fderiv ℝ η z I-P z*w z*η z :=
        add_nonneg (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (by positivity)) weak
    _=∫ z,w z^2*((fderiv ℝ ψ z 1)^2+(fderiv ℝ ψ z I)^2)+
        (fderiv ℝ w z 1*fderiv ℝ η z 1+fderiv ℝ w z I*fderiv ℝ η z I-P z*w z*η z) :=
        (integral_add energy rest).symm
    _=∫ z,(fderiv ℝ F z 1)^2+(fderiv ℝ F z I)^2-P z*F z^2 := by
        apply integral_congr_ae
        filter_upwards with z
        exact (pointwise z).symm

/-- The planar quadratic form of a Cartesian test equals the complex
coordinate integral of its complex lift. -/
theorem planarQuadraticEnergy_eq_complex_integral {W : ℂ → ℝ} {v : ℝ × ℝ → ℝ}
    (smoothV : ContDiff ℝ ∞ v) :
    planarQuadraticEnergy (fun p => W (planeComplex p)) v=
      ∫ z,(fderiv ℝ (scalarComplexLift v) z 1)^2+(fderiv ℝ (scalarComplexLift v) z I)^2-
        W z*scalarComplexLift v z^2 := by
  have derivative (z : ℂ) : fderiv ℝ (scalarComplexLift v) z=
      (fderiv ℝ v (z.re,z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap :=
    (((smoothV.differentiable (by simp)) (z.re,z.im)).hasFDerivAt.comp z
      Complex.equivRealProdCLM.hasFDerivAt).fderiv
  have point (z : ℂ) : planeComplex (z.re,z.im)=z := by
    simp only [planeComplex,mul_comm I,Complex.re_add_im]
  let Q : ℝ × ℝ → ℝ := fun p => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-
    W (planeComplex p)*v p^2
  have pointQ (z : ℂ) : Q (Complex.measurableEquivRealProd z)=
      (fderiv ℝ (scalarComplexLift v) z 1)^2+(fderiv ℝ (scalarComplexLift v) z I)^2-
        W z*scalarComplexLift v z^2 := by
    have first : fderiv ℝ (scalarComplexLift v) z 1=fderiv ℝ v (z.re,z.im) (1,0) := by
      rw [derivative,ContinuousLinearMap.comp_apply]
      rfl
    have second : fderiv ℝ (scalarComplexLift v) z I=fderiv ℝ v (z.re,z.im) (0,1) := by
      rw [derivative,ContinuousLinearMap.comp_apply]
      rfl
    rw [first,second]
    simp only [Q,Complex.measurableEquivRealProd_apply,point]
    rfl
  calc planarQuadraticEnergy (fun p => W (planeComplex p)) v=∫ p,Q p := rfl
    _=∫ z,Q (Complex.measurableEquivRealProd z) :=
        (Complex.volume_preserving_equiv_real_prod.integral_comp' Q).symm
    _=_ := by
        apply integral_congr_ae
        filter_upwards with z
        exact pointQ z

/-- Barta's argument for Cartesian tests: a positive classical
supersolution on an open set yields the planar stability inequality for
every Cartesian test whose complex lift is supported in the set. -/
theorem planar_positive_supersolution_quadratic_stable {N : Set ℂ} (openN : IsOpen N)
    {P w : ℂ → ℝ} (continuousP : ContinuousOn P N) (smoothW : ContDiffOn ℝ ∞ w N)
    (positiveW : ∀ z∈N,0< w z)
    (supersolution : ∀ z∈N,Laplacian.laplacian w z+P z*w z≤0)
    (v : ℝ × ℝ → ℝ) (smoothV : ContDiff ℝ ∞ v) (compactV : HasCompactSupport v)
    (supportV : tsupport (scalarComplexLift v) ⊆ N) :
    0≤ planarQuadraticEnergy (fun p => P (planeComplex p)) v := by
  rw [planarQuadraticEnergy_eq_complex_integral smoothV]
  exact planar_positive_supersolution_stable openN continuousP smoothW positiveW supersolution
    (smoothV.comp Complex.equivRealProdCLM.contDiff)
    (compactV.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph) supportV

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.contDiff_of_contDiffOn_of_zero_off
#print axioms TwoAxisHelicoid.continuous_of_continuousOn_of_zero_off
#print axioms TwoAxisHelicoid.integrable_of_continuousOn_of_zero_off
#print axioms TwoAxisHelicoid.planar_compact_directional_derivative_integral_zero
#print axioms TwoAxisHelicoid.planar_weak_supersolution
#print axioms TwoAxisHelicoid.planar_positive_supersolution_stable
#print axioms TwoAxisHelicoid.planarQuadraticEnergy_eq_complex_integral
#print axioms TwoAxisHelicoid.planar_positive_supersolution_quadratic_stable
