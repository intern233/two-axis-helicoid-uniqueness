import TwoAxisHelicoid.PaperSpinMorseNodeBoundaryPorts
import TwoAxisHelicoid.PaperSpinSpherePlaneCoordinateTransfer
import TwoAxisHelicoid.PaperSpinModelPlaneBoundaryBlocks
import TwoAxisHelicoid.PaperSpinPhysicalPlaneNodeChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

structure SpinMorseSphericalVertex (v:A.Vertex) where
  index:Type
  [finite_index:Finite index]
  block:SpinHoledSphere index
  chart:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  target:block.core⊆chart.target
  piece:spinSphericalPiece block chart=A.node v
  boundary:(⋃j:index,spinSphericalPort block chart j)=A.nodeLevelBoundary v

theorem spinModelPlaneHeight_abs (m:SpinMorsePlaneKind) {s:ℝ} (ss:s*s=1) (z:ℂ):|m.height s z|=|m.height 1 z|:=by
  cases m <;> simp [SpinMorsePlaneKind.height,abs_mul,spinSaddleSign_abs ss]

variable [Nonempty Y]

theorem SpinMorseModelAssembly.planeSphereVertex (T:S.Interval)
    (inc:(spinModelNodeSet (A.chart T).kind T.width (none:Option (A.chart T).index)).Nonempty):
    Nonempty (SpinMorseSphericalVertex A ⟨T,⟨none,inc⟩⟩):=by
  let P:=A.chart T
  let v:A.Vertex:=⟨T,⟨none,inc⟩⟩
  have non:P.kind≠.regular:=by
    obtain ⟨_,z,rfl⟩:=inc
    intro eq
    have no:∀ w:ℂ,w∈P.kind.region T.width→False:=by rw [eq];exact fun _ h=>h
    exact no z.1 z.2
  have tiny:P.kind=.saddle→T.width<1/4:=fun h=>by linarith [P.small_saddle h,A.positive T]
  obtain ⟨J,_,B,D,core,circles⟩:=spinPlane_spherical_block P.kind non T.positive tiny
  obtain ⟨c,ct,act⟩:=A.planeNodeChart T
  let G:=spinSphericalPlaneChart c D
  have pDom:P.kind.region T.width⊆c.target:=by
    rw [ct];exact P.kind.region_inside (lt_add_of_pos_right _ (A.positive T)) T.positive
  have xy (z:P.kind.region T.width):S.morse.height (c.symm z.1)-T.mid=P.kind.height P.sign z.1:=by
    rw [act]
    have h:=A.realize_level T (Sum.inr z)
    change _=T.mid+P.kind.height P.sign z.1 at h
    linarith
  have sectionImage:c.symm '' P.kind.region T.width=A.node v:=by
    ext y
    constructor
    · rintro ⟨z,m,rfl⟩;exact ⟨Sum.inr ⟨z,m⟩,⟨⟨z,m⟩,rfl⟩,(act ⟨z,m⟩).symm⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩;exact ⟨z.1,z.2,act z⟩
  have boundaryImage:c.symm '' spinModelPlaneBoundary P.kind T.width=A.nodeLevelBoundary v:=by
    ext y
    constructor
    · rintro ⟨z,⟨mz,bd⟩,rfl⟩
      refine ⟨sectionImage ▸ mem_image_of_mem _ mz,?_⟩
      change |S.morse.height (c.symm z)-T.mid|=T.width
      rw [xy ⟨z,mz⟩,spinModelPlaneHeight_abs P.kind P.sign_sq];exact bd
    · rintro ⟨m,b⟩
      obtain ⟨z,hz,rfl⟩:y∈c.symm '' P.kind.region T.width:=sectionImage.symm ▸ m
      change |S.morse.height (c.symm z)-T.mid|=T.width at b
      rw [xy ⟨z,hz⟩,spinModelPlaneHeight_abs P.kind P.sign_sq] at b
      exact ⟨z,⟨hz,b⟩,rfl⟩
  refine ⟨J,B,G,?_,?_,?_⟩
  · rw [core];exact spinSphericalPlaneChart_target c D pDom
  · change G.symm '' B.core=_
    rw [core,spinSphericalPlaneChart_image,sectionImage]
  · change (⋃j:J,G.symm '' B.circle j)=_
    rw [←image_iUnion,circles,spinSphericalPlaneChart_image,boundaryImage]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.planeSphereVertex
