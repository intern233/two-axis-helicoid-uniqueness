import TwoAxisHelicoid.PaperSpinMorseCoordinateDisk
import TwoAxisHelicoid.PaperRealPlanarBoundarySpin
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric TopologicalSpace Bundle
open scoped Topology ContDiff Manifold SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spin_chart_open_diffeomorphism (e:PartialDiffeomorph Rplane Rplane Y ℂ ∞) :
    let U : Opens Y:=⟨e.source,e.open_source⟩
    let D : Opens ℂ:=⟨e.target,e.open_target⟩
    U ≃ₘ^∞⟮Rplane,Rplane⟯ D := by
  let U : Opens Y:=⟨e.source,e.open_source⟩
  let D : Opens ℂ:=⟨e.target,e.open_target⟩
  let h : U ≃ₜ D := e.toOpenPartialHomeomorph.toHomeomorphSourceTarget
  refine { toEquiv:=h.toEquiv,contMDiff_toFun:=?_,contMDiff_invFun:=?_ }
  · apply (ContMDiff.subtypeVal_comp_iff D _).mp
    intro x
    exact ((e.contMDiffOn_toFun x.1 x.2).contMDiffAt (e.open_source.mem_nhds x.2)).comp x (openSubsetRealInclusion U).contMDiff.contMDiffAt
  · apply (ContMDiff.subtypeVal_comp_iff U _).mp
    intro x
    exact ((e.contMDiffOn_invFun x.1 x.2).contMDiffAt (e.open_target.mem_nhds x.2)).comp x (openSubsetRealInclusion D).contMDiff.contMDiffAt

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- Every actual embedded regular circle contained in a smooth chart disk
has zero spin in the ambient surface, regardless of its parametrization. -/
theorem spin_embedded_curve_in_coordinate_disk_zero
    (e:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {R:ℝ} (rp:0<R) (disk:e.target=ball 0 R)
    (u : SpinEmbeddedCircle Y) (inside : ∀q,u.curve.map q∈e.source) : u.curve.spinValue E μ sq=0 := by
  let U : Opens Y:=⟨e.source,e.open_source⟩
  let D : Opens ℂ:=⟨e.target,e.open_target⟩
  let F := spin_chart_open_diffeomorphism e
  let : ContractibleSpace D := by change ContractibleSpace e.target;rw [disk];exact (convex_ball ..).contractibleSpace ⟨0,mem_ball_self rp⟩
  let : ContractibleSpace U := F.toHomeomorph.contractibleSpace
  let : Subsingleton (geometricSingularH1 U) := geometricSingularH1_subsingleton_of_simplyConnected
  let lifted : C(OrientationCircle,U) := ⟨fun q=>⟨u.curve.map q,inside q⟩,u.curve.map.continuous.subtype_mk _⟩
  obtain ⟨v,_,same⟩ := certified_open_lift_embedded_curve U u lifted (fun _=>rfl)
  have eq := spinValue_congr_curve_map same
  let sqU := openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq
  obtain ⟨l,eval⟩ := SmoothPlanarSpin.spin_circle_character_of_real_planar (OpenSubsetSpinFiber U E)
    (openSubsetSpinSquare U E μ) sqU D F
  have van := eval v
  rw [Subsingleton.elim v.homology 0,map_zero] at van
  have restrict := spinEmbeddedTotalValue_includeOpen E μ sq (J:=Unit) U (fun _=>v)
  simpa [spinEmbeddedTotalValue,eq,van] using restrict
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_embedded_curve_in_coordinate_disk_zero
