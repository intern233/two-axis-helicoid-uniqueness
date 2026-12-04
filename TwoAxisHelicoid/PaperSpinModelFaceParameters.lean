import TwoAxisHelicoid.PaperSpinPlaneBoundaryEnumeration
import TwoAxisHelicoid.PaperSpinSurfaceAssemblyGraph

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric Manifold
open scoped Manifold ContDiff

def spinWallValue (d:ℝ) (up:Bool):ℝ:=if up then d else -d

theorem spinWallValue_mem {d:ℝ} (dp:0<d) (up:Bool): spinWallValue d up ∈ Icc (-d) d:=by
  cases up <;> simp [spinWallValue,dp.le]

def spinMorsePlaneSignedFace (k:SpinMorsePlaneKind) (s d:ℝ) (up:Bool):Set ℂ:=
  {z | z∈k.region d ∧ k.height s z=spinWallValue d up}

def spinWallPlaneUp (s:ℝ) (up:Bool):Bool:=if s=1 then up else !up

theorem spinSignedFace_eq (k:SpinMorsePlaneKind) {s:ℝ} (ss:s*s=1) (d:ℝ) (up:Bool):
    spinMorsePlaneSignedFace k s d up=spinMorsePlaneFace k (spinWallPlaneUp s up) d := by
  have pm:s=1 ∨ s= -1:=by apply sq_eq_sq_iff_eq_or_eq_neg.mp; simp [pow_two,ss]
  rcases pm with rfl|rfl
  · simp [spinMorsePlaneSignedFace,spinWallPlaneUp,spinMorsePlaneFace,spinWallValue]
  · ext z
    have ns:(-1:ℝ)≠1:=by norm_num
    cases k <;> cases up <;> simp [ns,neg_eq_iff_eq_neg,spinMorsePlaneSignedFace,spinWallPlaneUp,spinMorsePlaneFace,spinWallValue,SpinMorsePlaneKind.height,SpinMorsePlaneKind.region]

def spinSignedFaceCircles (k:SpinMorsePlaneKind) {s d:ℝ} (ss:s*s=1) (dp:0<d) (small:k=.saddle → d<1/4) (up:Bool):
    SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) (SpinMorsePlaneFaceIndex k (spinWallPlaneUp s up)) :=
  spinSignedFace_eq k ss d up ▸ (spinMorsePlaneFace_circles k (spinWallPlaneUp s up) dp small).some

variable {k:SpinMorsePlaneKind} {s d:ℝ} {I J:Type} {up:Bool}

def spinModelFaceEval (dp:0<d) (H:SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) J) (i:I⊕J) (q:OrientationCircle):
    SpinMorseModelParameter k I d :=
  match i with
  | .inl id=>.inl (⟨id,q⟩,⟨spinWallValue d up,spinWallValue_mem dp up⟩)
  | .inr j=>.inr ⟨(H.param ⟨j,q⟩).1,(H.param ⟨j,q⟩).2.1⟩

theorem spinModelFaceEval_continuous (dp:0<d) (H:SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) J) (i:I⊕J):
    Continuous (spinModelFaceEval dp H i) := by
  cases i with
  | inl i=>exact continuous_inl.comp ((continuous_sigmaMk (σ:=fun _:I=>OrientationCircle) (i:=i)).prodMk continuous_const)
  | inr j=>
    exact continuous_inr.comp ((continuous_subtype_val.comp (H.param.continuous.comp (continuous_sigmaMk (σ:=fun _:J=>OrientationCircle) (i:=j)))).subtype_mk _)

theorem spinModelFaceEval_height (dp:0<d) (H:SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) J) (i:I⊕J) (q:OrientationCircle):
    k.read s (spinModelFaceEval dp H i q)=spinWallValue d up := by
  cases i with
  | inl i=>rfl
  | inr j=>exact (H.param ⟨j,q⟩).2.2

theorem spinModelFaceEval_injective (dp:0<d) (H:SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) J):
    Injective (fun p:Σ _:I⊕J,OrientationCircle=>spinModelFaceEval dp H p.1 p.2):=by
  rintro ⟨i|j,q⟩ ⟨i'|j',q'⟩ eq
  · have eq2:(⟨i,q⟩:Σ _:I,OrientationCircle)=⟨i',q'⟩:=congrArg Prod.fst (Sum.inl.inj eq)
    cases eq2
    rfl
  · cases eq
  · cases eq
  · have eq2:H.param ⟨j,q⟩=H.param ⟨j',q'⟩:=Subtype.ext (congrArg (fun p:k.region d=>p.1) (Sum.inr.inj eq))
    have eq3:=H.param.injective eq2
    cases eq3
    rfl

theorem spinModelFaceEval_range (dp:0<d) (H:SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) J):
    range (fun p:Σ _:I⊕J,OrientationCircle=>spinModelFaceEval dp H p.1 p.2)={p | k.read s p=spinWallValue d up}:=by
  ext p
  constructor
  · rintro ⟨⟨i,q⟩,rfl⟩;exact spinModelFaceEval_height dp H i q
  · intro h
    rcases p with ⟨⟨i,q⟩,v⟩|z
    · exact ⟨⟨.inl i,q⟩,congrArg Sum.inl (Prod.ext rfl (Subtype.ext h.symm))⟩
    · let a:spinMorsePlaneSignedFace k s d up:=⟨z.1,z.2,h⟩
      obtain ⟨⟨j,q⟩,eq⟩:=H.param.surjective a
      exact ⟨⟨.inr j,q⟩,congrArg Sum.inr (Subtype.ext (congrArg (fun p:spinMorsePlaneSignedFace k s d up=>p.1) eq))⟩

def spinModelFaceHomeo [Finite I] [Finite J] (dp:0<d) (H:SpinMorseLevelCircles (spinMorsePlaneSignedFace k s d up) J):
    (Σ _:I⊕J,OrientationCircle) ≃ₜ {p:SpinMorseModelParameter k I d | k.read s p=spinWallValue d up} :=
  ((continuous_sigma_iff.mpr (spinModelFaceEval_continuous dp H)).isClosedEmbedding (spinModelFaceEval_injective dp H)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (spinModelFaceEval_range dp H))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModelFaceHomeo
