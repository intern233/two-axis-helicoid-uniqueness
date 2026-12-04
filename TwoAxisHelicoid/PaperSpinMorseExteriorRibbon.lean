import TwoAxisHelicoid.PaperSpinMorseCriticalExterior
import TwoAxisHelicoid.PaperSpinRegularLevelSmoothCircles
import TwoAxisHelicoid.PaperSpinResolvedSaddleHeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Metric
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

structure SpinMorseExteriorRibbon (f : Y→ℝ) (h a : ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞) where
  smoothing : ℝ
  positive : 0<smoothing
  index : Type
  [finite : Fintype index]
  circles : index→SpinEmbeddedCircle Y
  separated : spinEmbeddedFamilyApart circles
  active : Bool→index
  switched : Bool
  arcs : let A:=spinSaddlePhysicalArm c a smoothing true
         ∀ n,SpinExteriorArc (A n) (A (if switched then !n else n)) a
  matching : switched=true ↔ active false=active true
  separateArcs : Disjoint ((arcs false).path '' Icc 0 1) ((arcs true).path '' Icc 0 1)
  separateCircles : Disjoint (spinUntouchedSupport circles active) ((arcs false).path '' Icc 0 1 ∪ (arcs true).path '' Icc 0 1)
  cover : (f ⁻¹' {h}) \ spinSaddleCutSquare c a =
    spinUntouchedSupport circles active ∪ ((arcs false).path '' Icc 0 1 ∪ (arcs true).path '' Icc 0 1)

variable [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
  (μ : Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spinActualMorseExteriorRibbon {f : Y→ℝ} (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) {h s η a R : ℝ} (he : 0<η)
    (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {p : Y} (pc : p∈c.source) (cz : c p=0) (disk : c.target=ball 0 R)
    (ss : s*s=1) (ap : 0<a) (small : 7*a<R)
    (model : ∀ y∈c.source,f y=h+s*((c y).re^2-(c y).im^2)) (regular : ∀ y,f y∈Icc (h-η) (h+η) → y≠p → spinSurfaceRegularAt f y) :
    Nonempty (SpinMorseExteriorRibbon f h a c) := by
  have ck : IsCompact (f ⁻¹' Icc (h-η) (h+η)) := (isClosed_Icc.preimage sf.continuous).isCompact
  obtain ⟨k,kp,mk⟩ := spin_actual_saddle_has_common_exterior_arcs sf he ck c pc cz disk ss ap small model regular true
  obtain ⟨l,lp,make⟩ := spin_resolved_saddle_is_regular_level sf he ck c pc cz disk ss ap small model regular true
  let e := min (min k l) (a^2)/2
  have epos : 0<e := half_pos (lt_min (lt_min kp lp) (sq_pos_of_pos ap))
  have bound : e<min (min k l) (a^2) := half_lt_self (lt_min (lt_min kp lp) (sq_pos_of_pos ap))
  have ek := (lt_min_iff.mp (lt_min_iff.mp bound).1).1
  have el := (lt_min_iff.mp (lt_min_iff.mp bound).1).2
  obtain ⟨g,sg,eqg,regg,_⟩ := make e ⟨epos,el⟩
  obtain ⟨J,i,u,sep,cover⟩ := spinCompactRegularLevel_smoothCircles E μ sq sg regg
  obtain ⟨j,sw,P,m,da,dc,lv⟩ := mk e ⟨epos,ek⟩ u sep (cover.trans eqg.symm)
  have sn : s≠0 := by intro hh;rw [hh,zero_mul] at ss;exact zero_ne_one ss
  exact ⟨e,epos,J,u,sep,j,sw,P,m,da,dc,(spinMorse_level_outside_resolutions f c ap epos (lt_min_iff.mp bound).2.le sn model).trans (lv true)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinActualMorseExteriorRibbon
