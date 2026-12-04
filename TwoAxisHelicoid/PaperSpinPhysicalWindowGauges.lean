import TwoAxisHelicoid.PaperSpinPhysicalFamilyFrameRootsGeneral
import TwoAxisHelicoid.PaperSpinTimeHolomorphicFrames
import TwoAxisHelicoid.PaperSpinCompactTimeWindow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Bundle Topology
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 750000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart

variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    (S:SpinMarkedHolomorphicCover F) {mark:X} {p:Icc (0:ℝ) 1}
    (B:SpinFinitePhysicalWindow S.patch mark p.1) (T:SpinClosedTimeWindow p B.time)

abbrev spinWindowDisk (i:B.index) := closedBall (0:ℂ) (2*(B.window i).radius)
def spinWindowTime (i:B.index) (t:Icc T.l T.u) : (B.window i).time :=
  ⟨t.1,B.reads i (T.legal t.2)⟩

omit [ChartedSpace ℂ X] [IsManifold Cp ω X] in
theorem spinWindowTime_continuous (i:B.index) : Continuous (spinWindowTime S B T i) :=
  continuous_subtype_val.subtype_mk _

variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X))
    (A:SpinHolomorphicAtlas E μ)

structure SpinPhysicalWindowGauges where
  scale : ∀ i:B.index,C(Icc T.l T.u × spinWindowDisk S B i,ℂ)
  normalized : letI := A.fb
    ∀ i (v:Icc T.l T.u × spinWindowDisk S B i),
      let j:=i.1
      let η:=fun x=>nativeSpinSquareFiber E μ x (bundleUnitFrame E j x)
      let W:=B.window i
      let w:=W.plane (spinWindowTime S B T i v.1)
      (scale i v)^2*(nativePunctureFormCoefficient η (S.patch j).src (w.symm v.2.1) *
        spinMarkDz (fderiv ℝ w.symm v.2.1))=1

theorem SpinPhysicalWindowGauges.exists_of_square
    (base:∀ v,(μ v).1=v.1) (onto:Function.Surjective μ)
    (hom:∀ x (c:ℂ) (v:E x),nativeSpinSquareFiber E μ x (c•v)=c^2 • nativeSpinSquareFiber E μ x v)
    (src:∀ x,SpinReferenceAnalytic (S.patch x).src) :
    letI := A.fb
    (∀ x,(S.patch x).src.source ⊆ (trivializationAt ℂ E x).baseSet) →
    Nonempty (SpinPhysicalWindowGauges S B T E μ A) := by
  let := A.fb
  intro inside
  choose a h using fun i:B.index=>(B.window i).closed_spin_frame_normalizers_any_line E μ A base onto hom (src i.1).maximal i.1
    (T.contains.1.trans T.contains.2) (spinWindowTime S B T i) (spinWindowTime_continuous S B T i) (fun s=>T.within s.2) (inside i.1)
  exact ⟨⟨a,h⟩⟩

variable {S B T E μ A} (G:SpinPhysicalWindowGauges S B T E μ A)

theorem SpinPhysicalWindowGauges.nonzero (i:B.index) (v:Icc T.l T.u × spinWindowDisk S B i) : G.scale i v≠0 := by
  intro eq
  have law:=G.normalized i v
  simp [eq] at law

def SpinPhysicalWindowGauges.factor (i:B.index) (t:Icc T.l T.u) (w:ℂ):ℂ := spinDiskScale (G.scale i) t w

theorem SpinPhysicalWindowGauges.factor_nz (i:B.index) (t:Icc T.l T.u) (w:ℂ) : G.factor i t w≠0 :=
  spinDiskScale_nonzero _ (G.nonzero i) t w

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.exists_of_square
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.factor_nz
