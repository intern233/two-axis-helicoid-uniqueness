import TwoAxisHelicoid.PaperJoinedCrossingParameters
import TwoAxisHelicoid.PaperJoinedExteriorParameters
import TwoAxisHelicoid.PaperControlledJoinedTangent

/-! The genuine spin plus the intersection count is unchanged when an ordinary
crossing of two distinct (possibly self-intersecting) components is smoothed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem joined_smoothing_multiple_image (u v w : C(OrientationCircle,Y)) {W : Set Y}
    (R : SurfaceCrossingResolution (circleRealParameter u) (circleRealParameter v) W) (small : R.scale<1/8)
    (values : ∀ t∈Icc (0:ℝ) 1,w (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) :
    spinCurveMultipleImage w = spinCurveMultipleImage (spinResolvedMap (spinPairCircleMap u v)
      (spinCutExterior spinLeftCircleTime spinRightCircleTime R.scale) R.first R.second) := by
  let J := Icc (2*R.scale) (1-2*R.scale)
  let K := Ioo (-1:ℝ) 2
  obtain ⟨e,e₁,e₂,e₃,e₄⟩ := joinedCircle_parameter_equivalence u v w R small values
  obtain ⟨b,b₁,b₂⟩ := joined_exterior_parameter_equivalence R.scale_pos small
  let split := (Equiv.sumSumSumComm J K J K).trans (Equiv.sumCongr b (Equiv.refl _))
  let D := spinResolvedMap (spinPairCircleMap u v) (spinCutExterior spinLeftCircleTime spinRightCircleTime R.scale)
    R.first R.second
  let φ := e.symm.trans split
  have comm (x : OrientationCircle) : w x=D (φ x) := by
    obtain ⟨z,rfl⟩ := e.surjective x
    change w (e z)=D (split (e.symm (e z)))
    rw [Equiv.symm_apply_apply]
    rcases z with (t|t)|(t|t)
    · change w (e (Sum.inl (Sum.inl t)))=spinPairCircleMap u v (b (Sum.inl t)).val
      rw [e₁,b₁]
      rfl
    · exact e₂ t
    · change w (e (Sum.inr (Sum.inl t)))=spinPairCircleMap u v (b (Sum.inr t)).val
      rw [e₃,b₂]
      rfl
    · exact e₄ t
  ext q
  constructor
  · rintro ⟨s,t,ne,hs,ht⟩
    exact ⟨φ s,φ t,fun h=>ne (φ.injective h),(comm s).symm.trans hs,(comm t).symm.trans ht⟩
  · rintro ⟨s,t,ne,hs,ht⟩
    obtain ⟨a,rfl⟩ := φ.surjective s
    obtain ⟨b',rfl⟩ := φ.surjective t
    exact ⟨a,b',fun h=>ne (congrArg φ h),(comm a).trans hs,(comm b').trans ht⟩

theorem paper_joined_crossing_preserves_corrected_spin [T2Space Y]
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
    (fin : (spinCurveMultipleImage (spinPairCircleMap u.map v.map)).Finite)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let c := chartAt ℂ (circleRealParameter u.map 0)
    crossingDeterminant (deriv (c ∘ circleRealParameter u.map) 0) (deriv (c ∘ circleRealParameter v.map) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution (circleRealParameter u.map) (circleRealParameter v.map) U)
      (w : RegularSpinCurve Y),
      let M := spinCurveMultipleImage (spinPairCircleMap u.map v.map)
      circleRealParameter u.map 0∈U ∧ U≤W ∧ R.scale<1/8 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) ∧
      geometricCircleHomologyClass w.map = geometricCircleHomologyClass u.map+geometricCircleHomologyClass v.map ∧
      spinCurveMultipleImage w.map = M \ {circleRealParameter u.map 0} ∧
      (spinCurveMultipleImage w.map).ncard+1 = M.ncard ∧
      u.spinValue E μ hμ+v.spinValue E μ hμ+(M.ncard:ZMod 2)=
        w.spinValue E μ hμ+((spinCurveMultipleImage w.map).ncard:ZMod 2) := by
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
  obtain ⟨R,cut,sets,cards⟩ := compact_crossing_resolution_erases_multiple_point A
    spinLeftCircleTime spinRightCircleTime (fun _ _=>(op₁ _ isOpen_Ioo).union (op₂ _ isOpen_Ioo))
    hu hv cross (by intro h;cases h) fib fin U zu bound bp tr
  obtain ⟨w,sm,hw,eq,tan⟩ := build R cut
  have par := joined_smoothing_multiple_image u.map v.map w.map R sm eq
  have count : (spinCurveMultipleImage w.map).ncard+1 = (spinCurveMultipleImage A).ncard := by rw [par];exact cards
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) tan
  refine ⟨U,R,w,zu,inc,sm,hw,eq,?_,par.trans sets,count,?_⟩
  · simpa only [RegularSpinCurve.tangentClass,map_add,regularCurveTangentH1_projection] using base
  · change _+_+((spinCurveMultipleImage A).ncard:ZMod 2)=_
    rw [←count,Nat.cast_add,Nat.cast_one,u.spin_eq_character E μ hμ,v.spin_eq_character E μ hμ,
      w.spin_eq_character E μ hμ,tan,map_add]
    generalize surfaceTangentSpinCharacter E μ hμ u.tangentClass=x
    generalize surfaceTangentSpinCharacter E μ hμ v.tangentClass=y
    generalize ((spinCurveMultipleImage w.map).ncard:ZMod 2)=n
    have two : (1:ZMod 2)+1=0 := by decide
    calc
      x+1+(y+1)+(n+1) = x+y+1+n+(1+1) := by abel
      _ = _ := by rw [two,add_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_joined_crossing_preserves_corrected_spin
