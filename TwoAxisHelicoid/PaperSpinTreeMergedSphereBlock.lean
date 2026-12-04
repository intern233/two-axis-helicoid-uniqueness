import TwoAxisHelicoid.PaperSpinTransportDiskLoci
import TwoAxisHelicoid.PaperSpinPhysicalSeamExchange
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace SpinHoledSphere
variable {I:Type} (A:SpinHoledSphere I)
def otherHoles (i:I):Set SpinRiemannSphere:=⋃k:{k:I //k≠i},A.openHole k.val

theorem otherDisk_outside {i k:I} (ne:k≠i):
    (A.disk k).disk (A.disk k).radius⊆((A.disk i).disk (A.cut i))ᶜ:=by
  intro x h cuts
  exact Set.disjoint_left.mp (A.apart k i ne) h ((A.disk i).disk_subset (A.margin i).le cuts)

theorem otherHoles_outside (i:I):A.otherHoles i⊆((A.disk i).disk (A.cut i))ᶜ:=by
  intro x h;obtain ⟨k,hx⟩:=mem_iUnion.mp h
  exact A.otherDisk_outside k.property ((A.disk k.val).disk_subset (A.margin _).le (image_mono ball_subset_closedBall hx))

theorem core_separate (i:I):A.core=(A.openHole i∪A.otherHoles i)ᶜ:=by
  apply congrArg (fun U:Set SpinRiemannSphere=>Uᶜ)
  ext x;constructor
  · intro h;obtain ⟨k,hk⟩:=mem_iUnion.mp h
    by_cases e:k=i
    · exact Or.inl (e ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,e⟩,hk⟩)
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨i,h⟩
    · obtain ⟨k,hk⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨k.val,hk⟩
end SpinHoledSphere

namespace SpinTwoSphericalPieces
variable {Y I J:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (P:SpinTwoSphericalPieces Y I J)
abbrev Remaining:Type:={i:I //i≠P.i} ⊕ {j:J //j≠P.j}
def newDisk (F:SpinSphereDiffeomorphism):P.Remaining→SpinParamDisk SpinRiemannSphere
  | .inl i=>P.A.disk i
  | .inr j=>spinMovedDisk F (P.B.disk j)
def newCut:P.Remaining→ℝ
  | .inl i=>P.A.cut i
  | .inr j=>P.B.cut j

def mergedBlock (F:SpinSphereDiffeomorphism) (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):SpinHoledSphere P.Remaining:=by
  let D:=P.newDisk F
  have rpiece (j:{j:J // j≠P.j}):
      (D (.inr j)).disk (D (.inr j)).radius=F '' (P.B.disk j).disk (P.B.disk j).radius:=by
    change (spinMovedDisk F (P.B.disk j)).disk (spinMovedDisk F (P.B.disk j)).radius=_
    rw [spinMovedDisk_radius,spinMovedDisk_closed]
  have mixed (a:{i:I // i≠P.i}) (b:{j:J // j≠P.j}):Disjoint ((D (.inl a)).disk (D (.inl a)).radius)
      ((D (.inr b)).disk (D (.inr b)).radius):=by
    rw [rpiece]
    apply Set.disjoint_left.mpr
    rintro _ left ⟨v,right,rfl⟩
    have extB:=P.B.otherDisk_outside b.property right
    have innA:F v∈P.A.openHole P.i:=by rw [←(P.swaps_sides agree).1];exact mem_image_of_mem F extB
    exact P.A.otherDisk_outside a.property left (image_mono ball_subset_closedBall innA)
  refine { disk:=D
           cut:=P.newCut
           positive:=?_
           margin:=?_
           apart:=?_ }
  · rintro (i|j)
    · exact P.A.positive i
    · exact P.B.positive j
  · rintro (i|j)
    · exact P.A.margin i
    · change P.B.cut j<(spinMovedDisk F (P.B.disk j)).radius
      rw [spinMovedDisk_radius];exact P.B.margin j
  · rintro (i|j) (k|l) ne
    · exact P.A.apart i k (fun e=>ne (congrArg Sum.inl (Subtype.ext e)))
    · exact mixed i l
    · exact (mixed k j).symm
    · rw [rpiece,rpiece]
      exact Set.disjoint_image_of_injective F.injective (P.B.apart j l (fun e=>ne (congrArg Sum.inr (Subtype.ext e))))

theorem mergedBlock_holes (F:SpinSphereDiffeomorphism) (agree:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):
    (⋃k,(P.mergedBlock F agree).openHole k)=P.A.otherHoles P.i ∪ F '' P.B.otherHoles P.j:=by
  have moved (j:{j:J // j≠P.j}):(P.mergedBlock F agree).openHole (.inr j)=F '' P.B.openHole j:=spinMovedDisk_open F (P.B.disk j) (P.B.cut j)
  ext x;constructor
  · intro h;obtain ⟨i,hi⟩:=mem_iUnion.mp h
    cases i with
    | inl a=>exact Or.inl (mem_iUnion.mpr ⟨a,hi⟩)
    | inr b=>
      rw [moved] at hi;obtain ⟨u,hu,rfl⟩:=hi
      exact Or.inr ⟨u,mem_iUnion.mpr ⟨b,hu⟩,rfl⟩
  · rintro (a|⟨v,b,rfl⟩)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp a;exact mem_iUnion.mpr ⟨.inl i,hi⟩
    · obtain ⟨j,hj⟩:=mem_iUnion.mp b
      exact mem_iUnion.mpr ⟨.inr j,moved j ▸ mem_image_of_mem F hj⟩

end SpinTwoSphericalPieces
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.mergedBlock
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.mergedBlock_holes
