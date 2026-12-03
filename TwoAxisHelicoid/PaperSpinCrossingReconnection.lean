import TwoAxisHelicoid.PaperNonzeroTangentSpinCharacter
import TwoAxisHelicoid.PaperTopologicalSphereSimplyConnected

/-! Local reconnection of actual directed curves and the single-crossing spin correction. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
section Paths
variable {X : Type} [TopologicalSpace X]

/-- The starting point of a closed path may be moved by any connecting path. The witness is
an actual relative path homotopy, so this definition carries no homological equation. -/
def LoopHomotopicUpToBasePath {x y : X} (p : Path x x) (q : Path y y) : Prop :=
  ∃ h : Path x y, p.Homotopic ((h.trans q).trans h.symm)

theorem geometricLoopHomologyClass_of_basePath {x y : X} {p : Path x x} {q : Path y y}
    (h : LoopHomotopicUpToBasePath p q) :
    geometricLoopHomologyClass p = geometricLoopHomologyClass q := by
  obtain ⟨l,hl⟩ := h
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [generalLoopClass_opcycles,generalLoopClass_opcycles,generalPathEdgeClass_homotopic hl,
    generalPathEdgeClass_trans,generalPathEdgeClass_trans,generalPathEdgeClass_symm]
  abel

private theorem homotopicWithinPatch {W : Set X} (hw : IsSimplyConnected W)
    {b c : X} (p q : Path b c) (hp : range p ⊆ W) (hq : range q ⊆ W) : p.Homotopic q := by
  let _ := hw.simplyConnectedSpace
  have hb : b∈W := hp ⟨0,p.source⟩
  have hc : c∈W := hp ⟨1,p.target⟩
  let lift (a : Path b c) (ha : range a⊆W) : Path (⟨b,hb⟩ : W) ⟨c,hc⟩ :=
    { toFun := fun t => ⟨a t,ha ⟨t,rfl⟩⟩
      continuous_toFun := a.continuous.subtype_mk _
      source' := Subtype.ext a.source
      target' := Subtype.ext a.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(W,X))

/-- Two common outside arcs with a different pairing of their four endpoints in a simply
connected patch have the same total class in the true singular chain complex. -/
theorem geometricH1_local_reconnection {a b c d : X} (outside₁ : Path a b) (outside₂ : Path c d)
    (old₁ : Path b a) (old₂ : Path d c) (new₁ : Path b c) (new₂ : Path d a)
    {W : Set X} (simple : IsSimplyConnected W)
    (hold₁ : range old₁ ⊆ W) (hold₂ : range old₂ ⊆ W)
    (hnew₁ : range new₁ ⊆ W) (hnew₂ : range new₂ ⊆ W) :
    geometricLoopHomologyClass (((outside₁.trans new₁).trans outside₂).trans new₂) =
      geometricLoopHomologyClass (outside₁.trans old₁) + geometricLoopHomologyClass (outside₂.trans old₂) := by
  have bound : range ((old₁.trans new₂.symm).trans old₂) ⊆ W := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact union_subset (union_subset hold₁ hnew₂) hold₂
  have h := generalPathEdgeClass_homotopic
    (homotopicWithinPatch simple new₁ _ hnew₁ bound)
  simp only [generalPathEdgeClass_trans,generalPathEdgeClass_symm] at h
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_add]
  simp only [generalLoopClass_opcycles,generalPathEdgeClass_trans,h]
  abel
end Paths

section Curves
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A regular closed curve with its actual map, first derivative, and parameter. -/
structure RegularSpinCurve (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  map : C(OrientationCircle,Y)
  smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => map (t : OrientationCircle))
  regular : ∀ t : ℝ, surfaceCurveVelocity map t ≠ 0

namespace RegularSpinCurve
def tangentClass (u : RegularSpinCurve Y) := regularCurveTangentH1 u.map u.smooth u.regular

def tangentLoop (u : RegularSpinCurve Y) := regularCurveTangentLoop u.map u.smooth u.regular

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

def spinValue (u : RegularSpinCurve Y) := surfaceCurveSpinValue E μ hμ u.map u.smooth u.regular

theorem spin_eq_character (u : RegularSpinCurve Y) : u.spinValue E μ hμ =
    surfaceTangentSpinCharacter E μ hμ u.tangentClass + 1 :=
  surfaceCurveSpinValue_eq_tangent_character E μ hμ u.map u.smooth u.regular
end RegularSpinCurve

/-- A local reconnection in the *punctured tangent bundle*. The paths are actual continuous
outside and inside arcs with fixed endpoints. The original tangent loops and the smoothing are
identified by based-path homotopies. No homology, spin values, or intersection numbers are inputs. -/
structure TangentPatchReconnection (u v w : RegularSpinCurve Y) where
  a : SurfaceNonzeroTangent Y
  b : SurfaceNonzeroTangent Y
  c : SurfaceNonzeroTangent Y
  d : SurfaceNonzeroTangent Y
  outside₁ : Path a b
  outside₂ : Path c d
  old₁ : Path b a
  old₂ : Path d c
  new₁ : Path b c
  new₂ : Path d a
  patch : Set (SurfaceNonzeroTangent Y)
  simplyConnected : IsSimplyConnected patch
  old₁_mem : range old₁ ⊆ patch
  old₂_mem : range old₂ ⊆ patch
  new₁_mem : range new₁ ⊆ patch
  new₂_mem : range new₂ ⊆ patch
  first : LoopHomotopicUpToBasePath u.tangentLoop (outside₁.trans old₁)
  second : LoopHomotopicUpToBasePath v.tangentLoop (outside₂.trans old₂)
  resolved : LoopHomotopicUpToBasePath w.tangentLoop (((outside₁.trans new₁).trans outside₂).trans new₂)

theorem TangentPatchReconnection.tangent_homology {u v w : RegularSpinCurve Y}
    (r : TangentPatchReconnection u v w) : w.tangentClass = u.tangentClass+v.tangentClass := by
  change geometricLoopHomologyClass w.tangentLoop = geometricLoopHomologyClass u.tangentLoop +
    geometricLoopHomologyClass v.tangentLoop
  rw [geometricLoopHomologyClass_of_basePath r.first,geometricLoopHomologyClass_of_basePath r.second,
    geometricLoopHomologyClass_of_basePath r.resolved]
  exact geometricH1_local_reconnection r.outside₁ r.outside₂ r.old₁ r.old₂ r.new₁ r.new₂
    r.simplyConnected r.old₁_mem r.old₂_mem r.new₁_mem r.new₂_mem

theorem TangentPatchReconnection.surface_homology {u v w : RegularSpinCurve Y}
    (r : TangentPatchReconnection u v w) : geometricCircleHomologyClass w.map =
      geometricCircleHomologyClass u.map+geometricCircleHomologyClass v.map := by
  have h := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) r.tangent_homology
  simpa only [RegularSpinCurve.tangentClass,map_add,regularCurveTangentH1_projection] using h

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

/-- The +1 correction for joining two old directed loops into one, from actual path data.
Its derivation uses the spin character, the four local connections and the common outside arcs. -/
theorem surfaceCurveSpinValue_reconnection {u v w : RegularSpinCurve Y}
    (r : TangentPatchReconnection u v w) :
    w.spinValue E μ hμ = u.spinValue E μ hμ+v.spinValue E μ hμ+1 := by
  rw [w.spin_eq_character E μ hμ,u.spin_eq_character E μ hμ,v.spin_eq_character E μ hμ,r.tangent_homology,map_add]
  have two : (1:ZMod 2)+1=0 := by decide
  generalize surfaceTangentSpinCharacter E μ hμ u.tangentClass = x
  generalize surfaceTangentSpinCharacter E μ hμ v.tangentClass = y
  calc
    x+y+1=x+1+(y+1)+1-(1+1) := by abel
    _ = _ := by rw [two,sub_zero]

end Curves
end TwoAxisHelicoid.Paper
