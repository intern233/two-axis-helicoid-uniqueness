import TwoAxisHelicoid.PaperRotationalSignOfActualDiskNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology RealInnerProductSpace ContDiff

theorem PhysicalLeafConormalData.euclidean_test_primitive {U:Set E3}(R:PhysicalLeafConormalData U)
    {Z:ℂ→E3}{z:ℂ}{T:ℂ→L[ℝ]E3}(der:HasFDerivAt Z T z)(inside:∀ᶠ w in 𝓝 z,Z w∈U):
    HasFDerivAt (R.primitive ∘ Z) ((-(rawCrossContinuous (surfaceCartesianEquiv (R.normal (Z z))))).comp
      (surfaceCartesianEquiv.toContinuousLinearMap.comp T)) z:=by
  have test:=R.differential ℂ (surfaceCartesianEquiv ∘ Z) z _ (surfaceCartesianEquiv.hasFDerivAt.comp z der)
    (by simpa only [Function.comp_apply,surfaceEuclidean_toCartesian] using inside)
  simpa only [Function.comp_def,surfaceEuclidean_toCartesian] using test

/-- The physical conormal primitive of an invariant parametrized disk
transforms under the half-turn by a reversed sign and one translation. -/
theorem invariant_disk_primitive_reverses_up_to_one_translation
    {U:Set E3}(R:PhysicalLeafConormalData U)(H:E3 ≃ₗᵢ[ℝ] E3)(Q:RawSpatialCoordinates ≃L[ℝ] RawSpatialCoordinates)
    (cart:∀y:E3,surfaceCartesianEquiv (H y)=Q (surfaceCartesianEquiv y))
    (cross:∀u v,Q (u ⨯₃ v)=Q u ⨯₃ Q v)(inv:MapsTo H U U)
    (W:ℂ→E3)(onto:W '' ball (0:ℂ) 1=U)
    (regular:∀z∈ball (0:ℂ) 1,DifferentiableAt ℝ W z ∧ Injective (fderiv ℝ W z))
    {p:E3}(base:p∈U)(seed:R.normal (H p)= -H (R.normal p)):
    ∀y∈U,R.primitive (H y)+Q (R.primitive y)=R.primitive (H p)+Q (R.primitive p):=by
  have sign:=conormal_on_invariant_physical_disk_has_constant_reversing_sign R H inv W onto regular base seed
  let F:=fun y:E3=>R.primitive (H y)+Q (R.primitive y)
  let D:=ball (0:ℂ) 1
  have maps:MapsTo W D U:=fun z hz=>onto ▸ mem_image_of_mem W hz
  have zero(z:ℂ)(hz:z∈D):HasFDerivAt (F ∘ W) (0:ℂ→L[ℝ]RawSpatialCoordinates) z:=by
    let T:=fderiv ℝ W z
    have d:HasFDerivAt W T z:=(regular z hz).1.hasFDerivAt
    have nb:∀ᶠ w in 𝓝 z,W w∈U:=Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>maps hw)
    have Hder:=H.toContinuousLinearEquiv.hasFDerivAt.comp z d
    have original:=R.euclidean_test_primitive d nb
    have rotated:=R.euclidean_test_primitive Hder (nb.mono fun w hw=>inv hw)
    have both:=rotated.add (Q.hasFDerivAt.comp z original)
    convert both using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      change 0= -(surfaceCartesianEquiv (R.normal (H (W z))) ⨯₃ surfaceCartesianEquiv (H (T v)))+
        Q (-(surfaceCartesianEquiv (R.normal (W z)) ⨯₃ surfaceCartesianEquiv (T v)))
      simp [sign _ (maps hz),cart,cross]
  have constOn(z w:ℂ)(hz:z∈D)(hw:w∈D):F (W z)=F (W w):=(convex_ball (0:ℂ) 1).is_const_of_fderivWithin_eq_zero
    (fun q hq=>(zero q hq).differentiableAt.differentiableWithinAt)
    (fun q hq=>(zero q hq).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn q hq)) hz hw
  intro y hy
  obtain ⟨z,hz,rfl⟩:=onto.symm ▸ hy
  obtain ⟨w,hw,rfl⟩:=onto.symm ▸ base
  exact constOn z w hz hw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalLeafConormalData.euclidean_test_primitive
#print axioms TwoAxisHelicoid.Paper.invariant_disk_primitive_reverses_up_to_one_translation
