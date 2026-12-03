import TwoAxisHelicoid.PaperSmoothCrossingTangentPaths

/-! Homology of actual local transverse resolutions transported to an arbitrary surface tangent chart. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

private theorem mappedReconnection {A X : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [TopologicalSpace X] (F : C(A,X)) {a b c d : A}
    (outside₁ : Path (F a) (F b)) (outside₂ : Path (F c) (F d))
    (old₁ : Path b a) (old₂ : Path d c) (new₁ : Path b c) (new₂ : Path d a) :
    geometricLoopHomologyClass (((outside₁.trans (new₁.map F.continuous)).trans outside₂).trans (new₂.map F.continuous)) =
      geometricLoopHomologyClass (outside₁.trans (old₁.map F.continuous)) +
      geometricLoopHomologyClass (outside₂.trans (old₂.map F.continuous)) := by
  have homo := (SimplyConnectedSpace.paths_homotopic new₁ ((old₁.trans new₂.symm).trans old₂)).map F
  simp only [Path.map_trans,← Path.map_symm] at homo
  have h := generalPathEdgeClass_homotopic homo
  simp only [generalPathEdgeClass_trans,generalPathEdgeClass_symm] at h
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_add]
  simp only [generalLoopClass_opcycles,generalPathEdgeClass_trans,h]
  abel

private def withinPath {A : Type} [TopologicalSpace A] {a b : A} (p : Path a b)
    {S : Set A} (h : range p⊆S) (ha : a∈S) (hb : b∈S) : Path (⟨a,ha⟩ : S) ⟨b,hb⟩ :=
  ⟨⟨fun t=>⟨p t,h ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩

/-- A base coordinate in the specified chart target and a nonzero measured chart velocity
give a point in the genuine punctured tangent bundle. -/
def crossingSurfaceFrameMap {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (y : Y) (D A : Set ℂ) (inc : D⊆(chartAt ℂ y).target) (absent : (0:ℂ)∉A) :
    C((D ×ˢ A),SurfaceNonzeroTangent Y) := by
  let c := chartAt ℂ y
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
  let base := fun x : D ×ˢ A => c.symm x.1.1
  have base_mem (x : D ×ˢ A) : base x∈e.baseSet := c.map_target (inc x.2.1)
  have bc : Continuous base :=
    c.continuousOn_symm.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun x => inc x.2.1)
  let vec := fun x : D ×ˢ A => e.symm (base x) x.1.2
  have vn (x : D ×ˢ A) : vec x≠0 := by
    have he := congrArg Prod.snd (e.apply_mk_symm (base_mem x) x.1.2)
    intro hz
    change e.symm (base x) x.1.2=0 at hz
    rw [hz,e.apply_eq_prod_continuousLinearEquivAt ℂ (base x) (base_mem x),map_zero] at he
    change (0:ℂ)=x.1.2 at he
    exact absent (he.symm ▸ x.2.2)
  let v := fun x : D ×ˢ A => (⟨base x,vec x⟩ : TangentBundle 𝓘(ℂ) Y)
  have cont : Continuous v :=
    e.continuousOn_symm.comp_continuous (bc.prodMk (continuous_snd.comp continuous_subtype_val))
      (fun x => ⟨base_mem x,Set.mem_univ _⟩)
  exact ⟨fun x => ⟨v x,vn x⟩,cont.subtype_mk _⟩

/-- The inverse tangent chart has the two prescribed coordinates in the actual bundles. -/
theorem crossingSurfaceFrameMap_coordinates {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (y : Y) (D A : Set ℂ) (inc : D⊆(chartAt ℂ y).target)
    (absent : (0:ℂ)∉A) (x : D ×ˢ A) :
    let V := crossingSurfaceFrameMap y D A inc absent x
    chartAt ℂ y V.1.1=x.1.1 ∧ (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y V.1).2=x.1.2 := by
  dsimp only
  constructor
  · exact (chartAt ℂ y).right_inv (inc x.2.1)
  · exact congrArg Prod.snd ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).apply_mk_symm
      (show (chartAt ℂ y).symm x.1.1 ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).baseSet from
        (chartAt ℂ y).map_target (inc x.2.1)) x.1.2)

namespace CrossingTangentPaths
variable {u v : ℝ → ℂ} {D : Set ℂ}
abbrev coordinatePatch (u v : ℝ → ℂ) (D : Set ℂ) := D ×ˢ crossingTangentCone (deriv u 0) (deriv v 0)
variable (P : CrossingTangentPaths u v D)
def uMinus : coordinatePatch u v D := ⟨_,P.old₁_range ⟨0,P.old₁.source⟩⟩
def uPlus : coordinatePatch u v D := ⟨_,P.old₁_range ⟨1,P.old₁.target⟩⟩
def vMinus : coordinatePatch u v D := ⟨_,P.old₂_range ⟨0,P.old₂.source⟩⟩
def vPlus : coordinatePatch u v D := ⟨_,P.old₂_range ⟨1,P.old₂.target⟩⟩

def oldU : Path P.uMinus P.uPlus := withinPath P.old₁ P.old₁_range _ _
def oldV : Path P.vMinus P.vPlus := withinPath P.old₂ P.old₂_range _ _
def newUV : Path P.uMinus P.vPlus := withinPath P.new₁ P.new₁_range _ _
def newVU : Path P.vMinus P.uPlus := withinPath P.new₂ P.new₂_range _ _

/-- The four constructed local paths, closed with any two outside paths in the actual
nonzero tangent bundle, give the stated sum in that bundle's singular homology. -/
theorem actual_tangent_homology {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (y : Y) (conv : Convex ℝ D) (inc : D⊆(chartAt ℂ y).target) :
    let F := crossingSurfaceFrameMap y D _ inc (crossingTangentCone_missing_zero (deriv u 0) (deriv v 0))
    ∀ (outside₁ : Path (F P.uPlus) (F P.uMinus)) (outside₂ : Path (F P.vPlus) (F P.vMinus)),
    geometricLoopHomologyClass (((outside₁.trans (P.newUV.map F.continuous)).trans outside₂).trans (P.newVU.map F.continuous)) =
      geometricLoopHomologyClass (outside₁.trans (P.oldU.map F.continuous)) +
      geometricLoopHomologyClass (outside₂.trans (P.oldV.map F.continuous)) := by
  intro F out₁ out₂
  have cp : Convex ℝ (coordinatePatch u v D) := conv.prod (crossingTangentCone_convex _ _)
  let _ := cp.contractibleSpace ⟨P.uMinus.1,P.uMinus.2⟩
  exact mappedReconnection F out₁ out₂ P.oldU P.oldV P.newUV P.newVU

/-- As soon as the original two tangent loops and the new tangent loop are obtained by
closing the constructed local velocity paths along common exterior arcs, their three
actual spin windings satisfy the correction formula. All local path witnesses are already
constructed by the existence theorem for CrossingTangentPaths. -/
theorem actual_spin_correction {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y]
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (y : Y) (conv : Convex ℝ D) (inc : D⊆(chartAt ℂ y).target)
    (k l w : RegularSpinCurve Y) :
    let F := crossingSurfaceFrameMap y D _ inc (crossingTangentCone_missing_zero (deriv u 0) (deriv v 0))
    ∀ (outside₁ : Path (F P.uPlus) (F P.uMinus)) (outside₂ : Path (F P.vPlus) (F P.vMinus)),
    LoopHomotopicUpToBasePath k.tangentLoop (outside₁.trans (P.oldU.map F.continuous)) →
    LoopHomotopicUpToBasePath l.tangentLoop (outside₂.trans (P.oldV.map F.continuous)) →
    LoopHomotopicUpToBasePath w.tangentLoop (((outside₁.trans (P.newUV.map F.continuous)).trans outside₂).trans (P.newVU.map F.continuous)) →
    w.spinValue E μ hμ=k.spinValue E μ hμ+l.spinValue E μ hμ+1 := by
  intro F o₁ o₂ hk hl hw
  have hclass : w.tangentClass=k.tangentClass+l.tangentClass := by
    change geometricLoopHomologyClass w.tangentLoop=_+_
    change geometricLoopHomologyClass w.tangentLoop=geometricLoopHomologyClass k.tangentLoop+geometricLoopHomologyClass l.tangentLoop
    rw [geometricLoopHomologyClass_of_basePath hk,geometricLoopHomologyClass_of_basePath hl,geometricLoopHomologyClass_of_basePath hw]
    exact P.actual_tangent_homology y conv inc o₁ o₂
  rw [w.spin_eq_character E μ hμ,k.spin_eq_character E μ hμ,l.spin_eq_character E μ hμ,hclass,map_add]
  have two : (1:ZMod 2)+1=0 := by decide
  generalize surfaceTangentSpinCharacter E μ hμ k.tangentClass = x
  generalize surfaceTangentSpinCharacter E μ hμ l.tangentClass = z
  calc
    x+z+1=x+1+(z+1)+1-(1+1) := by abel
    _ = _ := by rw [two,sub_zero]
end CrossingTangentPaths
end TwoAxisHelicoid.Paper
