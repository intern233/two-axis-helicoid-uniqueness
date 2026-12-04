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

theorem paper_join_with_unchanged_trace (D : C(Z,Y))
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (u v : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (cross : circleRealParameter u.map 0=circleRealParameter v.map 0)
    (fiber₁ : ∀ q,u.map q=u.map 0 → q=0) (fiber₂ : ∀ q,v.map q=u.map 0 → q=0)
    (away : ∀ z,D z≠u.map (spinCircleParameter 0))
    (fin : (spinCurveMultipleImage (spinSumMap D (spinPairCircleMap u.map v.map))).Finite)
    (ordinary : ∀ x y z,spinNoTripleAt (spinSumMap D (spinPairCircleMap u.map v.map)) x y z)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let c := chartAt ℂ (circleRealParameter u.map 0)
    crossingDeterminant (deriv (c ∘ circleRealParameter u.map) 0) (deriv (c ∘ circleRealParameter v.map) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution (circleRealParameter u.map) (circleRealParameter v.map) U)
      (w : RegularSpinCurve Y),
      let M := spinCurveMultipleImage (spinSumMap D (spinPairCircleMap u.map v.map))
      let A := spinSumMap D w.map
      circleRealParameter u.map 0∈U ∧ U≤W ∧ R.scale<1/8 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) ∧
      geometricCircleHomologyClass w.map = geometricCircleHomologyClass u.map+geometricCircleHomologyClass v.map ∧
      spinCurveMultipleImage A = M \ {circleRealParameter u.map 0} ∧
      (spinCurveMultipleImage A).ncard+1 = M.ncard ∧
      u.spinValue E μ hμ+v.spinValue E μ hμ+(M.ncard:ZMod 2)=
        w.spinValue E μ hμ+((spinCurveMultipleImage A).ncard:ZMod 2) ∧
      (∀ q∈U,q∉spinCurveMultipleImage A) ∧ (∀ x y z,spinNoTripleAt A x y z) ∧
      ∀ q∈spinCurveMultipleImage A,∀ᶠ z in 𝓝 q,z∈range (spinSumMap D (spinPairCircleMap u.map v.map)) ↔ z∈range A := by
  intro c tr
  obtain ⟨U,bound,zu,inc,bp,build⟩ := every_small_crossing_resolution_has_joined_tangent_sum u v hu hv cross W cw tr
  let A := spinPairCircleMap u.map v.map
  have op : IsOpenMap spinCircleParameter := QuotientAddGroup.isOpenMap_coe
  have op₁ : IsOpenMap spinLeftCircleTime := isOpenMap_inl.comp op
  have op₂ : IsOpenMap spinRightCircleTime := isOpenMap_inr.comp op
  have fib (q : OrientationCircle ⊕ OrientationCircle) (eq : A q=A (spinLeftCircleTime 0)) :
      q=spinLeftCircleTime 0 ∨ q=spinRightCircleTime 0 := by
    rcases q with a|a
    · left
      apply congrArg Sum.inl
      simpa [spinCircleParameter] using fiber₁ a (by simpa [A,spinPairCircleMap,spinLeftCircleTime,spinCircleParameter] using eq)
    · right
      apply congrArg Sum.inr
      simpa [spinCircleParameter] using fiber₂ a (by simpa [A,spinPairCircleMap,spinLeftCircleTime,spinCircleParameter] using eq)
  obtain ⟨N,R,zn,sub,cut,sets,cards,clear,no,trace⟩ := compact_spectator_resolution_preserves_trace_germs A D
    spinLeftCircleTime spinRightCircleTime (fun _ _=>(op₁ _ isOpen_Ioo).union (op₂ _ isOpen_Ioo))
    hu hv cross (by intro h;cases h) fib away fin ordinary U zu bound bp tr
  let R' := R.enlarge (show (N:Set Y)⊆(U:Set Y) from sub)
  obtain ⟨w,sm,hw,eq,tan⟩ := build R' cut
  have params := spinFiberParam_with_spectators (⇑A) (⇑D) spinLeftCircleTime spinRightCircleTime R.scale R.first R.second
    (⇑w.map) (actual_join_preserves_fiber_parameters u.map v.map w.map R sm eq)
  let M := spinCurveMultipleImage (spinSumMap D A)
  let newM := spinCurveMultipleImage (spinSumMap D w.map)
  have par := params.multipleImage
  have count : newM.ncard+1=M.ncard := (congrArg (fun S : Set Y=>S.ncard+1) par).trans cards
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) tan
  refine ⟨N,R,w,zn,fun _ h=>inc (sub h),sm,hw,eq,?_,par.trans sets,count,?_,
    fun q h=>par.symm ▸ clear q h,params.noTriple no,?_⟩
  · simpa only [RegularSpinCurve.tangentClass,map_add,regularCurveTangentH1_projection] using base
  · change _+_+(M.ncard:ZMod 2)=_+(newM.ncard:ZMod 2)
    rw [←count,Nat.cast_add,Nat.cast_one,u.spin_eq_character E μ hμ,v.spin_eq_character E μ hμ,
      w.spin_eq_character E μ hμ,tan,map_add]
    generalize surfaceTangentSpinCharacter E μ hμ u.tangentClass=x
    generalize surfaceTangentSpinCharacter E μ hμ v.tangentClass=y
    generalize (newM.ncard:ZMod 2)=n
    have two : (1:ZMod 2)+1=0 := by decide
    calc
      x+1+(y+1)+(n+1) = x+y+1+n+(1+1) := by abel
      _ = _ := by rw [two,add_zero]

  · intro q h
    have old := trace q (par ▸ h)
    change ∀ᶠ z in 𝓝 q,z∈range (spinSumMap D A) ↔ z∈range (spinSumMap D w.map)
    rw [show range (spinSumMap D w.map)=_ from params.range]
    exact old

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_join_with_unchanged_trace
