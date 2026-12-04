import TwoAxisHelicoid.PaperCompactSurgeryUnchangedTrace
import TwoAxisHelicoid.PaperActualSmoothingFibers
import TwoAxisHelicoid.PaperSelfCrossingCorrectedSpin

/-! Actual correction formulas in the presence of arbitrary compact spectator
families. The two original ordinary-curve properties are preserved globally. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2100000
variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable [TopologicalSpace Z] [CompactSpace Z]

theorem paper_split_with_unchanged_trace (D : C(Z,Y))
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (u : RegularSpinCurve Y) (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (cross : circleRealParameter u.map 0=circleRealParameter u.map s)
    (fiber : ∀ x,u.map x = u.map 0 → x=0 ∨ x=(s:OrientationCircle))
    (away : ∀ z,D z≠u.map (spinCircleParameter 0))
    (fin : (spinCurveMultipleImage (spinSumMap D u.map)).Finite)
    (ordinary : ∀ x y z,spinNoTripleAt (spinSumMap D u.map) x y z)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let f := circleRealParameter u.map
    let g := fun t : ℝ=>f (t+s)
    let c := chartAt ℂ (f 0)
    crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ g) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution f g U) (w₁ w₂ : RegularSpinCurve Y),
      let A := Sum.elim (⇑D) (Sum.elim (⇑w₁.map) (⇑w₂.map))
      let M := spinCurveMultipleImage A
      f 0∈U ∧ U≤W ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₁.map) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₂.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w₁.map (t : OrientationCircle)=
        selfCrossingComponentTimeline g R.first R.scale (1-s) (selfCrossingCurveDuration R.scale (1-s)*t)) ∧
      (∀ t∈Icc (0:ℝ) 1,w₂.map (t : OrientationCircle)=
        selfCrossingComponentTimeline f R.second R.scale s (selfCrossingCurveDuration R.scale s*t)) ∧
      geometricCircleHomologyClass u.map = geometricCircleHomologyClass w₁.map+geometricCircleHomologyClass w₂.map ∧
      M = spinCurveMultipleImage (spinSumMap D u.map) \ {f 0} ∧
      M.ncard+1 = (spinCurveMultipleImage (spinSumMap D u.map)).ncard ∧
      u.spinValue E μ hμ + ((spinCurveMultipleImage (spinSumMap D u.map)).ncard:ZMod 2) =
        w₁.spinValue E μ hμ + w₂.spinValue E μ hμ + (M.ncard:ZMod 2) ∧
      (∀ q∈U,q∉M) ∧ (∀ x y z,spinNoTripleAt A x y z) ∧
      ∀ q∈M,∀ᶠ z in 𝓝 q,z∈range (spinSumMap D u.map) ↔ z∈range A := by
  intro f g c tr
  obtain ⟨U,bound,zu,inc,bp,build⟩ := every_small_self_crossing_resolution_has_tangent_sum u hu s hs cross W cw tr
  have op : IsOpenMap spinCircleParameter := QuotientAddGroup.isOpenMap_coe
  have op₂ : IsOpenMap (spinShiftedParameter s) := op.comp (isOpenMap_add_right s)
  have sg : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ g :=
    hu.comp ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun t : ℝ=>t+s)).contMDiff)
  have cr : u.map (spinCircleParameter 0)=u.map (spinShiftedParameter s 0) := by
    change f 0=f (0+s)
    simpa only [zero_add] using cross
  have diff : spinCircleParameter 0 ≠ spinShiftedParameter s 0 := by
    intro h
    have x : ((0:ℝ):OrientationCircle)=(s:OrientationCircle) := by simpa [spinCircleParameter,spinShiftedParameter] using h
    have z : (0:ℝ)∈Ico (0:ℝ) (0+1) := by norm_num
    have s0 : s∈Ico (0:ℝ) (0+1) := ⟨hs.1.le,by linarith [hs.2]⟩
    exact hs.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) z s0).mp x)
  have fib (x : OrientationCircle) (eq : u.map x=u.map (spinCircleParameter 0)) :
      x=spinCircleParameter 0 ∨ x=spinShiftedParameter s 0 := by
    simpa [spinCircleParameter,spinShiftedParameter] using fiber x (by simpa [spinCircleParameter] using eq)
  obtain ⟨N,R,zn,sub,cut,sets,cards,clear,no,trace⟩ := compact_spectator_resolution_preserves_trace_germs u.map D
    spinCircleParameter (spinShiftedParameter s) (fun _ _=>(op _ isOpen_Ioo).union (op₂ _ isOpen_Ioo))
    hu sg cr diff fib away fin ordinary U zu bound bp tr
  let R' := R.enlarge (show (N:Set Y)⊆(U:Set Y) from sub)
  obtain ⟨w₁,w₂,sm₁,sm₂,sw₁,sw₂,v₁,v₂,tan⟩ := build R' cut
  have param := spinFiberParam_with_spectators (⇑u.map) (⇑D) spinCircleParameter (spinShiftedParameter s) R.scale R.first R.second
    (Sum.elim (⇑w₁.map) (⇑w₂.map)) (actual_split_preserves_fiber_parameters u.map w₁.map w₂.map R.first R.second R.scale_pos sm₁ sm₂ v₁ v₂)
  let A := Sum.elim (⇑D) (Sum.elim (⇑w₁.map) (⇑w₂.map))
  let M := spinCurveMultipleImage A
  have par := param.multipleImage
  have count : M.ncard+1=(spinCurveMultipleImage (spinSumMap D u.map)).ncard :=
    (congrArg (fun S : Set Y=>S.ncard+1) par).trans cards
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) tan.symm
  refine ⟨N,R,w₁,w₂,zn,fun _ h=>inc (sub h),sw₁,sw₂,v₁,v₂,?_,par.trans sets,count,?_,
    fun q h=>par.symm ▸ clear q h,param.noTriple no,?_⟩
  · simpa only [RegularSpinCurve.tangentClass,map_add,regularCurveTangentH1_projection] using base
  · change u.spinValue E μ hμ + ((spinCurveMultipleImage (spinSumMap D u.map)).ncard:ZMod 2) =
      w₁.spinValue E μ hμ+w₂.spinValue E μ hμ+(M.ncard:ZMod 2)
    rw [←count,Nat.cast_add,Nat.cast_one,u.spin_eq_character E μ hμ,w₁.spin_eq_character E μ hμ,
      w₂.spin_eq_character E μ hμ,←tan,map_add]
    abel

  · intro q h
    have old := trace q (par ▸ h)
    change ∀ᶠ z in 𝓝 q,z∈range (spinSumMap D u.map) ↔ z∈range A
    rw [show range A=_ from param.range]
    exact old

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_split_with_unchanged_trace
