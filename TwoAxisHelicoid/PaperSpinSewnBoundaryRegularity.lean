import TwoAxisHelicoid.PaperSpinPhysicalFaceSewing
import TwoAxisHelicoid.PaperSpinCylinderFaceSmoothTransfer
import TwoAxisHelicoid.PaperSpinCurveParameterSmoothness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y]
  {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S) (T:S.Interval) (up:Bool)

def SpinMorseModelAssembly.sideLift (i:A.FaceIndex T up) (q:OrientationCircle):spinPhysicalMorseBand S.morse.height T.mid (T.width+A.margin T) :=
  (A.chart T).parametrization.symm (spinMorseModelInclude (A.chart T).kind (A.chart T).index T.positive (le_add_of_nonneg_right (A.positive T).le)
    (spinModelFaceEval T.positive (A.planeFace T up) i q))

theorem SpinMorseModelAssembly.sideLift_val (i:A.FaceIndex T up) (q:OrientationCircle):(A.sideLift T up i q).1=A.sideEval T up i q:=rfl

omit [T2Space Y] in
theorem SpinMorseModelAssembly.sideLift_continuous (i:A.FaceIndex T up):Continuous (A.sideLift T up i) :=
  (A.chart T).parametrization.symm.continuous.comp ((spinMorseModelInclude_continuous _ _ T.positive (le_add_of_nonneg_right (A.positive T).le)).comp
    (spinModelFaceEval_continuous T.positive (A.planeFace T up) i))

omit [T2Space Y] in
theorem SpinMorseModelAssembly.sideLift_coord (i:A.FaceIndex T up) (q:OrientationCircle):
    (A.chart T).parametrization (A.sideLift T up i q)=spinMorseModelInclude _ _ T.positive (le_add_of_nonneg_right (A.positive T).le)
      (spinModelFaceEval T.positive (A.planeFace T up) i q):=(A.chart T).parametrization.apply_symm_apply _

variable [IsManifold 𝓘(ℂ) ω Y]

theorem SpinMorseModelAssembly.sideEval_regular (i:A.FaceIndex T up) (t:ℝ):
    SmoothRegularSurfaceGerm (fun x:ℝ=>A.sideEval T up i (x:OrientationCircle)) t := by
  let γ (x:ℝ):=A.sideLift T up i (x:OrientationCircle)
  have cγ:Continuous γ:=(A.sideLift_continuous T up i).comp (AddCircle.continuous_mk' (1:ℝ))
  have patches:=(A.chart T).smooth (γ t)
  cases i with
  | inl j=>
    have coord (x:ℝ): (A.chart T).parametrization (γ x)=Sum.inl (⟨j,(x:OrientationCircle)⟩,
        spinMorseTimeInclude (le_add_of_nonneg_right (A.positive T).le) ⟨spinWallValue T.width up,spinWallValue_mem T.positive up⟩):=A.sideLift_coord T up (.inl j) _
    rcases patches with p|⟨z,F,G,eq,_⟩
    · exact spinCirclePatch_curve_regular cγ p coord
    · rw [coord] at eq;cases eq
  | inr j=>
    let C:=A.planeFace T up
    let u:=C.circles j
    have coord (x:ℝ): ∃ z:(A.chart T).kind.region (T.width+A.margin T),(A.chart T).parametrization (γ x)=Sum.inr z ∧ z.1=u.curve.map (x:OrientationCircle):=by
      exact ⟨_,A.sideLift_coord T up (.inr j) _,C.value j _⟩
    rcases patches with ⟨i,θ,e,F,G,eq,_⟩|p
    · obtain ⟨z,zz,_⟩:=coord t
      rw [zz] at eq;cases eq
    · exact spinRightPatch_curve_regular cγ (u:=circleRealParameter u.curve.map) ⟨u.smooth t,u.curve.regular t⟩ p coord

def SpinMorseModelAssembly.sideCircle (i:A.FaceIndex T up):SpinEmbeddedCircle Y:=by
  let c:C(OrientationCircle,Y):=⟨A.sideEval T up i,A.sideEval_continuous T up i⟩
  have ss:ContMDiff 𝓘(ℝ) Rp ∞ (circleRealParameter c):=fun t=>(A.sideEval_regular T up i t).smooth
  refine ⟨⟨c,ss.of_le (by simp),fun t=>(A.sideEval_regular T up i t).regular⟩,ss,?_⟩
  intro x y eq
  have h:(A.sideHomeo T up) ⟨i,x⟩=(A.sideHomeo T up) ⟨i,y⟩:=Subtype.ext eq
  exact congrArg Sigma.snd ((A.sideHomeo T up).injective h)

theorem SpinMorseModelAssembly.sew_smooth_lift {T U:S.Interval} (wall:T.hi=U.lo) (i:A.FaceIndex T true):
    ∃ (m:ℤ) (g:ℝ→ℝ), ContDiff ℝ ∞ g ∧ (∀t,deriv g t≠0) ∧
      (∀t:ℝ,(g t:OrientationCircle)=spinCircleUnionComponent (A.sew wall) i (t:OrientationCircle)) ∧
      ∀t,g (t+1)=g t+m:=by
  let k:=spinCircleUnionComponent (A.sew wall) i
  obtain ⟨m,g,cg,lift,period⟩:=orientationCircle_degree_exists k.continuous
  let rhs:=A.sideCircle U false (spinCircleUnionPermutation (A.sew wall) i)
  let lhs:=A.sideCircle T true i
  have eq (t:ℝ):rhs.curve.map (g t:OrientationCircle)=lhs.curve.map (t:OrientationCircle):=
    (congrArg rhs.curve.map (lift t)).trans (A.sew_circle wall i _)
  obtain ⟨s,r⟩:=spin_reparametrization_lift_smooth rhs lhs cg eq
  exact ⟨m,g,s,r,lift,period⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.sew_smooth_lift
