import TwoAxisHelicoid.PaperSpinSphericalPlaneVertex
import TwoAxisHelicoid.PaperSpinPhysicalCylinderNodeChart
import TwoAxisHelicoid.PaperSpinClosedAnnulusParameters
import TwoAxisHelicoid.PaperSpinRoundSphereBlocks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [Nonempty Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)
theorem SpinMorseModelAssembly.cylinderSphereVertex (T:S.Interval) (i:(A.chart T).index)
    (inc:(spinModelNodeSet (A.chart T).kind T.width (some i)).Nonempty):
    Nonempty (SpinMorseSphericalVertex A ⟨T,⟨some i,inc⟩⟩):=by
  let v:A.Vertex:=⟨T,⟨some i,inc⟩⟩
  let d:=T.width
  have dp:0<d:=T.positive
  let u:=Real.exp (-d)
  have up:0<u:=Real.exp_pos _
  have u1:u<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have ui:u⁻¹=Real.exp d:=by dsimp [u];rw [Real.exp_neg,inv_inv]
  obtain ⟨B,hcore,inner,outer⟩:=spinRound_annulus_sphere_block up u1
  rw [ui] at hcore outer
  let circ:=sphere (0:ℂ) u ∪ sphere (0:ℂ) (Real.exp d)
  have cut:(⋃j:Bool,B.circle j)=SpinRiemannSphere.finite '' circ:=by
    change _=SpinRiemannSphere.finite '' (_ ∪ _);rw [image_union,←inner,←outer]
    ext z
    constructor
    · intro m;obtain ⟨j,m⟩:=mem_iUnion.mp m;cases j
      · exact Or.inl m
      · exact Or.inr m
    · rintro (m|m)
      · exact mem_iUnion.mpr ⟨false,m⟩
      · exact mem_iUnion.mpr ⟨true,m⟩
  obtain ⟨c,ct,act⟩:=A.cylinderNodeChart T i
  let D:=Diffeomorph.refl Rp ℂ ∞
  let G:=spinSphericalPlaneChart c D
  have dom:spinMorseAnnularClosed d⊆c.target:=by
    rw [ct]
    intro z hz
    exact ⟨(Real.exp_lt_exp.mpr (by dsimp [d];linarith [A.positive T])).trans_le hz.1,hz.2.trans_lt (Real.exp_lt_exp.mpr (lt_add_of_pos_right _ (A.positive T)))⟩
  have xy (q:OrientationCircle) (r:Icc (-d) d):S.morse.height (c.symm (spinMorsePhysicalRing q r.1))-T.mid=r.1:=by
    rw [show c.symm (spinMorsePhysicalRing q r.1)=_ from act q r]
    have h:=A.realize_level T (Sum.inl (⟨i,q⟩,r))
    change _=T.mid+r.1 at h;linarith
  have body:c.symm '' spinMorseAnnularClosed d=A.node v:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩;obtain ⟨q,r,rfl⟩:=(spinMorseRing_ispresent d z).mp hz
      exact ⟨Sum.inl (⟨i,q⟩,r),⟨(q,r),rfl⟩,(act q r).symm⟩
    · rintro ⟨_,⟨⟨q,r⟩,rfl⟩,rfl⟩;exact ⟨_,(spinMorseRing_ispresent d _).mpr ⟨q,r,rfl⟩,act q r⟩
  have rim:c.symm '' circ=A.nodeLevelBoundary v:=by
    ext y
    constructor
    · rintro ⟨z,m,rfl⟩;obtain ⟨q,r,rfl,ar⟩:=(spinMorseRing_boundary dp z).mp m
      exact ⟨body ▸ mem_image_of_mem _ ((spinMorseRing_ispresent d _).mpr ⟨q,r,rfl⟩),by change |S.morse.height _-T.mid|=d;rw [xy,ar]⟩
    · rintro ⟨m,b⟩
      obtain ⟨z,hz,rfl⟩:y∈c.symm '' spinMorseAnnularClosed d:=body.symm ▸ m
      obtain ⟨q,r,rfl⟩:=(spinMorseRing_ispresent d z).mp hz
      change |S.morse.height _-T.mid|=d at b
      rw [xy] at b
      exact ⟨_,(spinMorseRing_boundary dp _).mpr ⟨q,r,rfl,b⟩,rfl⟩
  refine ⟨Bool,B,G,?_,?_,?_⟩
  · rw [hcore];exact spinSphericalPlaneChart_target c D dom
  · change G.symm '' B.core=_
    rw [hcore];exact (spinSphericalPlaneChart_image c D (spinMorseAnnularClosed d)).trans body
  · change (⋃j:Bool,G.symm '' B.circle j)=_
    rw [←image_iUnion,cut];exact (spinSphericalPlaneChart_image c D circ).trans rim

theorem SpinMorseModelAssembly.everySphericalVertex (v:A.Vertex):Nonempty (SpinMorseSphericalVertex A v):=by
  obtain ⟨T,⟨p,hp⟩⟩:=v
  cases p with
  | none=>exact A.planeSphereVertex T hp
  | some i=>exact A.cylinderSphereVertex T i hp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.everySphericalVertex
