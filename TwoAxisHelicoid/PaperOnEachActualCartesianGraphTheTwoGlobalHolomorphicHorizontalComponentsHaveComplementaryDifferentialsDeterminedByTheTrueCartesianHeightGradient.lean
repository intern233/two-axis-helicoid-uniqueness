import TwoAxisHelicoid.PaperTheActualGlobalPhysicalHorizontalProjectionOfOneEmbeddedHarmonicDiskSplitsIntoAHolomorphicCoordinateAndAnAntiholomorphicCoordinateOnThatSameDisk
import TwoAxisHelicoid.PaperTheSmallHorizontalConjugateCoordinateOfAnyTrueOrientedConformalGraphHasExactlyItsQuadraticSlopeErrorTensorWithTheSignDeterminedByTheActualJacobian
import TwoAxisHelicoid.PaperEmbeddedDiskSmoothPhysicalLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- At an actual physical near-horizontal graph point the sign of the true transition Jacobian chooses which global horizontal component is the small one. The derivative of that component is exactly the same quadratic slope tensor on both orientation branches. -/
theorem on_a_genuine_cartesian_minimal_graph_the_signed_small_global_horizontal_coordinate_has_exactly_the_quadratic_slope_differential
    {n:E3}(unit:‖n‖=1)(Z Y:ℂ→E3)(G A B:ℂ→ℂ)(α β:E3→ℂ)(h:ℂ→ℝ){z:ℂ}
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖)
    (aa:AnalyticOnNhd ℂ A complexUnitDisk)(ab:AnalyticOnNhd ℂ B complexUnitDisk)
    (physical:∀w∈complexUnitDisk,A w=α (Z w) ∧ B w=β (Z w) ∧ concentrationPlaneProjection unit (Z w)=A w+starRingEnd ℂ (B w))
    (maps:∀t,G t∈complexUnitDisk ∧ Z (G t)=Y t)(dG:DifferentiableAt ℝ G z)(dh:DifferentiableAt ℝ h z)
    (graph:Y=ᶠ[𝓝 z] fun t=>concentrationPlaneInclusion unit t+h t • n):
    let p:ℂ:=⟨fderiv ℝ h z 1,fderiv ℝ h z I⟩
    let j:=‖fderiv ℝ Z (G z) 1‖^2*((fderiv ℝ G z 1).re*(fderiv ℝ G z I).im-(fderiv ℝ G z 1).im*(fderiv ℝ G z I).re)
    |j|=horizontalGraphAreaFactor p ∧ j≠0 ∧ DifferentiableAt ℝ (α∘Y) z ∧ DifferentiableAt ℝ (fun t=>starRingEnd ℂ (β (Y t))) z ∧
      (0<j→∀v,fderiv ℝ (fun t=>starRingEnd ℂ (β (Y t))) z v=horizontalGraphConjugateError p v) ∧
      (j<0→∀v,fderiv ℝ (α∘Y) z v=horizontalGraphConjugateError p v):=by
  let w:=G z
  let p:ℂ:=⟨fderiv ℝ h z 1,fderiv ℝ h z I⟩
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  let C:=fderiv ℝ Z w
  let V:=fderiv ℝ G z
  let L:=P.comp C
  let j:=‖C 1‖^2*((V 1).re*(V I).im-(V 1).im*(V I).re)
  have hw:w∈complexUnitDisk:=(maps z).1
  have gz:=geo w hw
  have cz:HasFDerivAt Z C w:=(gz.1.1.differentiableAt (by simp)).hasFDerivAt
  have eZY:Z ∘ G=Y:=funext (fun t=>(maps t).2)
  have de(v:ℂ):C (V v)=J v+fderiv ℝ h z v • n:=by
    have d1:HasFDerivAt Y (C.comp V) z:=eZY▸(cz.comp z dG.hasFDerivAt)
    have d2:=(J.hasFDerivAt.add (dh.hasFDerivAt.smul_const n)).congr_of_eventuallyEq graph
    exact congrArg (fun K:ℂ→L[ℝ]E3=>K v) (d1.unique d2)
  have JP:=concentrationPlaneProjection_properties unit
  have lv(v:ℂ):L (V v)=v:=by
    change P (C (V v))=v
    rw [de,map_add,map_smul,show P n=0 from JP.2.1,smul_zero,add_zero]
    exact JP.1 _
  have jn(v:ℂ):inner ℝ (J v) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates unit) v).property
  have nj(v:ℂ):inner ℝ n (J v)=0:=(real_inner_comm _ _).trans (jn v)
  have metric(v:ℂ):‖C 1‖^2*‖V v‖^2=‖v‖^2+(fderiv ℝ h z v)^2:=by
    rw [←mul_pow,←complex_linear_parameter_conformal_speed C gz.2.1 gz.2.2,de,norm_add_sq_real,real_inner_smul_right,jn,norm_smul,JP.2.2.2,unit,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have mix:‖C 1‖^2*inner ℝ (V 1) (V I)=p.re*p.im:=by
    rw [←conformal_linear_inner C gz.2.1 gz.2.2,de,de,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,jn,nj,real_inner_self_eq_norm_sq,unit]
    have jj:inner ℝ (J 1) (J I)=0:=by change inner ℝ ((normalReferencePlaneCoordinates unit) 1) ((normalReferencePlaneCoordinates unit) I)=0;rw [(normalReferencePlaneCoordinates unit).inner_map_map];simp [Complex.inner]
    rw [jj]
    dsimp only [p]
    ring
  obtain ⟨ja,nn,algebra⟩:=the_signed_quarter_turn_of_the_true_conformal_inverse_graph_disk_gives_exactly_the_quadratic_horizontal_error_tensor L V p (‖C 1‖^2) (lv 1) (lv I) (by simpa only [norm_one,one_pow] using metric 1) (by simpa only [Complex.norm_I,one_pow] using metric I) mix
  let a:=deriv A w
  let b:=deriv B w
  have da:=((aa w hw).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have db:=((ab w hw).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have eq:P∘Z=ᶠ[𝓝 w] fun t=>A t+starRingEnd ℂ (B t):=by filter_upwards [isOpen_ball.mem_nhds hw] with t ht using (physical t ht).2.2
  have lf(s:ℂ):L s=s*a+starRingEnd ℂ (s*b):=by
    have alt:=(da.add (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w db)).congr_of_eventuallyEq eq
    exact congrArg (fun K:ℂ→L[ℝ]ℂ=>K s) ((P.hasFDerivAt.comp w cz).unique alt)
  have rot(s:ℂ):L (I*s)=I*(s*a-starRingEnd ℂ (s*b)):=by
    rw [lf,mul_assoc,mul_assoc,map_mul,Complex.conj_I]
    ring
  have pair(v:ℂ):V v*a+starRingEnd ℂ (V v*b)=v:=(lf _).symm.trans (lv v)
  have ea:α∘Y=A∘G:=funext fun t=>by change α (Y t)=A (G t);rw [←(maps t).2];exact (physical _ (maps t).1).1.symm
  have eb:(fun t=>starRingEnd ℂ (β (Y t)))=fun t=>Complex.conjCLE (B (G t)):=funext fun t=>by rw [←(maps t).2,←(physical _ (maps t).1).2.1];rfl
  have dα:=(da.comp z dG.hasFDerivAt)
  have dβ:=(Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w db).comp z dG.hasFDerivAt
  rw [ea,eb]
  refine ⟨ja,nn,dα.differentiableAt,dβ.differentiableAt,?_,?_⟩
  · intro pos v
    have sig:j=1*horizontalGraphAreaFactor p:=by rw [←ja,one_mul,abs_of_pos pos]
    have id:=algebra 1 sig v
    rw [rot] at id
    change ((fderiv ℝ ((Complex.conjCLE.toContinuousLinearMap ∘ B)∘G) z) v)=_
    rw [dβ.fderiv]
    change starRingEnd ℂ (V v*b)=_
    rw [←id]
    simp only [Complex.ofReal_one,one_mul,←mul_assoc,Complex.I_mul_I,neg_one_mul]
    linear_combination (pair v)/2
  · intro neg v
    have sig:j=(-1)*horizontalGraphAreaFactor p:=by rw [←ja,abs_of_neg neg];ring
    have id:=algebra (-1) sig v
    rw [rot] at id
    rw [dα.fderiv]
    change V v*a=_
    rw [←id]
    simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,←mul_assoc,Complex.I_mul_I,neg_neg,one_mul]
    linear_combination (pair v)/2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_genuine_cartesian_minimal_graph_the_signed_small_global_horizontal_coordinate_has_exactly_the_quadratic_slope_differential
