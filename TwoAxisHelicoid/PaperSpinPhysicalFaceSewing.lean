import TwoAxisHelicoid.PaperSpinModelFaceParameters
import TwoAxisHelicoid.PaperSpinCircleUnionPermutation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped Manifold ContDiff

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

def SpinMorseBandSchedule.Interval.wall {S:SpinMorseBandSchedule Y} (T:S.Interval) (up:Bool):ℝ:=if up then T.hi else T.lo

theorem SpinMorseBandSchedule.Interval.wall_eq {S:SpinMorseBandSchedule Y} (T:S.Interval) (up:Bool):
    T.wall up=T.mid+spinWallValue T.width up:=by
  cases up <;> simp only [SpinMorseBandSchedule.Interval.wall,spinWallValue,Bool.false_eq_true,ite_false,ite_true,SpinMorseBandSchedule.Interval.mid,SpinMorseBandSchedule.Interval.width] <;> ring

def SpinMorseModelAssembly.planeFace (T:S.Interval) (up:Bool):=
  spinSignedFaceCircles (A.chart T).kind (A.chart T).sign_sq T.positive (fun e=>by linarith [(A.chart T).small_saddle e,A.positive T]) up

abbrev SpinMorseModelAssembly.FaceIndex (T:S.Interval) (up:Bool) :=
  (A.chart T).index ⊕ SpinMorsePlaneFaceIndex (A.chart T).kind (spinWallPlaneUp (A.chart T).sign up)

instance SpinMorseModelAssembly.finiteFaceIndex (T:S.Interval) (up:Bool):Finite (A.FaceIndex T up):=by
  let _ : Finite (A.chart T).index:=(A.chart T).finite_index
  unfold SpinMorseModelAssembly.FaceIndex
  infer_instance

variable [T2Space Y]

def SpinMorseModelAssembly.sideEval (T:S.Interval) (up:Bool) (i:A.FaceIndex T up) (q:OrientationCircle):Y:=
  A.realize ⟨T,spinModelFaceEval T.positive (A.planeFace T up) i q⟩

theorem SpinMorseModelAssembly.sideEval_level (T:S.Interval) (up:Bool) (i:A.FaceIndex T up) (q:OrientationCircle):
    S.morse.height (A.sideEval T up i q)=T.wall up:=by
  rw [T.wall_eq,SpinMorseModelAssembly.sideEval,A.realize_level,spinModelFaceEval_height]

theorem SpinMorseModelAssembly.sideEval_continuous (T:S.Interval) (up:Bool) (i:A.FaceIndex T up):
    Continuous (A.sideEval T up i):=(continuous_subtype_val.comp (A.slabChart T).continuous).comp
      (spinModelFaceEval_continuous T.positive (A.planeFace T up) i)

theorem SpinMorseModelAssembly.sideEval_range (T:S.Interval) (up:Bool):
    range (fun u:Σ _:A.FaceIndex T up,OrientationCircle=>A.sideEval T up u.1 u.2)=S.morse.height ⁻¹' {T.wall up}:=by
  ext y
  constructor
  · rintro ⟨⟨i,q⟩,rfl⟩;exact A.sideEval_level T up i q
  · intro fy
    change S.morse.height y=T.wall up at fy
    have ins:y∈S.slab T:=by
      change S.morse.height y∈Icc T.lo T.hi
      rw [fy]
      cases up
      · exact ⟨le_rfl,T.2.1.le⟩
      · exact ⟨T.2.1.le,le_rfl⟩
    let p:=(A.slabChart T).symm ⟨y,ins⟩
    have eq:A.realize ⟨T,p⟩=y:=congrArg Subtype.val ((A.slabChart T).apply_symm_apply ⟨y,ins⟩)
    have val:(A.chart T).kind.read (A.chart T).sign p=spinWallValue T.width up:=by
      have l:=A.realize_level T p
      rw [eq,fy,T.wall_eq] at l
      linarith
    obtain ⟨u,eu⟩:=show p∈range (fun a:Σ _:A.FaceIndex T up,OrientationCircle=>spinModelFaceEval T.positive (A.planeFace T up) a.1 a.2) from spinModelFaceEval_range T.positive (A.planeFace T up) ▸ val
    exact ⟨u,(congrArg (fun b:A.Piece T=>A.realize ⟨T,b⟩) eu).trans eq⟩

def SpinMorseModelAssembly.sideHomeo (T:S.Interval) (up:Bool):
    (Σ _:A.FaceIndex T up,OrientationCircle) ≃ₜ S.morse.height ⁻¹' {T.wall up}:=
  ((continuous_sigma_iff.mpr (A.sideEval_continuous T up)).isClosedEmbedding
    ((A.realize_injective_on_piece T).comp (spinModelFaceEval_injective T.positive (A.planeFace T up)))).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (A.sideEval_range T up))

def SpinMorseModelAssembly.sew {T U:S.Interval} (wall:T.hi=U.lo):
    (Σ _:A.FaceIndex T true,OrientationCircle) ≃ₜ Σ _:A.FaceIndex U false,OrientationCircle :=
  ((A.sideHomeo T true).trans (Homeomorph.setCongr (congrArg (fun v:ℝ=>S.morse.height ⁻¹' {v}) wall))).trans (A.sideHomeo U false).symm

theorem SpinMorseModelAssembly.sew_eq {T U:S.Interval} (wall:T.hi=U.lo) (p:Σ _:A.FaceIndex T true,OrientationCircle) :
    A.sideEval U false ((A.sew wall p).1) ((A.sew wall p).2)=A.sideEval T true p.1 p.2:=by
  exact congrArg Subtype.val ((A.sideHomeo U false).apply_symm_apply _)

theorem SpinMorseModelAssembly.sew_circle {T U:S.Interval} (wall:T.hi=U.lo) (i:A.FaceIndex T true) (q:OrientationCircle):
    A.sideEval U false (spinCircleUnionPermutation (A.sew wall) i) (spinCircleUnionComponent (A.sew wall) i q)=A.sideEval T true i q:=by
  have eq:=A.sew_eq wall ⟨i,q⟩
  rwa [spinCircleUnionComponent_eq] at eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.sew_circle
