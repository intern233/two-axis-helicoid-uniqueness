import TwoAxisHelicoid.PaperSpinDefiniteSlabSeparation
import TwoAxisHelicoid.PaperSpinSeparatedFiberValue
import TwoAxisHelicoid.PaperSpinSeparatedSlabParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle Metric
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- Crossing one definite Morse critical point in a compact band preserves
the total corrected winding of every embedded multicurve covering the full
fiber, in both directions. Regularity is required solely outside its disk. -/
theorem spin_definite_critical_slab_preserves_total {f:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    {h s r R:ℝ} (c:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y ℂ ∞)
    (disk:c.target=ball 0 R) (ss:s*s=1) (rp:0<r) (rr:r<R)
    (model : ∀w∈c.source,f w=h+s*(c w).re^2+s*(c w).im^2)
    (ck:IsCompact (f ⁻¹' Icc (h-r^2) (h+r^2)))
    (reg:∀y,f y∈Icc (h-r^2) (h+r^2)→y∉c.source→spinSurfaceRegularAt f y) (z:ZMod 2) :
    spinRealizedOn E μ sq (f ⁻¹' {h-s*r^2}) z ↔ spinRealizedOn E μ sq (f ⁻¹' {h+s*r^2}) z := by
  let K:=f ⁻¹' Icc (h-r^2) (h+r^2) \ c.source
  let L:=c.symm '' closedBall (0:ℂ) r
  obtain ⟨kc,lc,sep,split⟩:=spin_definite_slab_separation c disk ss rp rr model ck
  have includeL:L⊆c.source := by
    rintro _ ⟨v,vb,rfl⟩
    exact c.map_target (disk ▸ closedBall_subset_ball rr vb)
  obtain ⟨empty,cap,capImage,capZero⟩:=spin_definite_morse_disk_crossing E μ sq c disk ss rp rr model
  have endpoints:h-s*r^2∈Icc (h-r^2) (h+r^2) ∧ h+s*r^2∈Icc (h-r^2) (h+r^2) := by
    have sign:(s-1)*(s+1)=0 := by nlinarith
    rcases mul_eq_zero.mp sign with e|e
    · have eq:s=1 := by linarith
      subst s;constructor <;> constructor <;> nlinarith [sq_nonneg r]
    · have eq:s= -1 := by linarith
      subst s;constructor <;> constructor <;> nlinarith [sq_nonneg r]
  have first : K ∩ f ⁻¹' {h-s*r^2}=f ⁻¹' {h-s*r^2} := by
    apply inter_eq_right.mpr
    intro y lev
    change f y=h-s*r^2 at lev
    refine ⟨show f y∈Icc (h-r^2) (h+r^2) by rw [lev];exact endpoints.1,fun ys=>?_⟩
    exact (notMem_empty y) (empty ▸ (show y∈c.source ∩ f ⁻¹' {h-s*r^2} from ⟨ys,lev⟩))
  have travel {r₀ r₁:ℝ} (h₀:r₀∈Icc (h-r^2) (h+r^2)) (h₁:r₁∈Icc (h-r^2) (h+r^2))
      (input:spinRealizedOn E μ sq (K ∩ f ⁻¹' {r₀}) z) : spinRealizedOn E μ sq (K ∩ f ⁻¹' {r₁}) z := by
    obtain ⟨J,inst,u,au,cu,su⟩ := input
    obtain ⟨v,av,cv,sv⟩:=spin_separated_regular_slab_preserves_spin E μ sq sf kc lc.isClosed sep split (fun y m=>reg y m.1 m.2) h₀ h₁ u au cu
    exact ⟨J,inst,v,av,cv,(Finset.sum_congr rfl (fun j _=>sv j)).trans su⟩
  constructor
  · intro hz
    have regular:=travel endpoints.1 endpoints.2 (first.symm ▸ hz)
    have localSpin:=spin_realized_single E μ sq cap
    have dis:Disjoint (K∩f ⁻¹' {h+s*r^2}) (range cap.curve.map) := by
      rw [capImage];exact disjoint_left.mpr (fun _ a b=>a.1.2 b.1)
    have eqAll:(K∩f ⁻¹' {h+s*r^2}) ∪ range cap.curve.map=f ⁻¹' {h+s*r^2} := by
      rw [capImage]
      ext y
      constructor
      · exact fun h=>h.elim And.right And.right
      · intro lev
        by_cases yS:y∈c.source
        · exact Or.inr ⟨yS,lev⟩
        · exact Or.inl ⟨⟨show f y∈Icc (h-r^2) (h+r^2) by change f y=h+s*r^2 at lev;rw [lev];exact endpoints.2,yS⟩,lev⟩
    simpa only [eqAll,capZero,add_zero] using spin_realized_disjoint_union E μ sq dis regular localSpin
  · intro hz
    have inside:f ⁻¹' {h+s*r^2} ⊆ K ∪ L := by
      intro y m;apply split;change f y=h+s*r^2 at m;change f y∈Icc (h-r^2) (h+r^2);rw [m];exact endpoints.2
    have cut:=spin_realized_restrict_zero_region E μ sq kc.isClosed lc.isClosed sep inside (fun u hit=>
      spin_embedded_curve_in_coordinate_disk_zero E μ sq c (rp.trans rr) disk u (fun q=>includeL (hit (mem_range_self q)))) hz
    exact first ▸ travel endpoints.2 endpoints.1 cut
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_definite_critical_slab_preserves_total
