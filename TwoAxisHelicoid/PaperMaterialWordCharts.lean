import TwoAxisHelicoid.PaperRootedChartRelations
import TwoAxisHelicoid.PaperPhysicalRankWindow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped unitInterval

/-- Actual ordered chart functions and their integer transition maps.
The extra outer layer contains the endpoint of every registered edge. -/
structure MaterialWordCharts {ι : Type*} {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω)
    (N : ℕ) (D : G.Edge→ℤ) (H : ℂ→Set ℝ) (P : ι→(ℂ→ℝ)→Prop) where
  lower : integerWordWindow D (N+1) → ι → ℂ→ℝ
  upper : integerWordWindow D (N+1) → ι → ℂ→ℝ
  lower_property : ∀ s i,P i (lower s i)
  upper_property : ∀ s i,P i (upper s i)
  physical : ∀ s i z,z∈G.disk i → lower s i z∈H z ∧ upper s i z∈H z ∧ lower s i z<upper s i z
  increasing : ∀ i z,z∈G.disk i →
    StrictMono (fun s=>lower s i z) ∧ StrictMono (fun s=>upper s i z)
  transition : ∀ e:G.Edge,∀ s:ℤ,∀ h:s∈integerWordWindow D N,
    let x : integerWordWindow D (N+1) := ⟨s,integerWordWindow_mono D (Nat.le_succ N) h⟩
    let y : integerWordWindow D (N+1) := ⟨s+D e,integerWordWindow_next D h e⟩
    EqOn (lower x e.val.1) (lower y e.val.2) (G.disk e.val.1 ∩ G.disk e.val.2) ∧
    EqOn (upper x e.val.1) (upper y e.val.2) (G.disk e.val.1 ∩ G.disk e.val.2)

theorem assemble_material_word_charts {ι : Type*} {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω)
    (N : ℕ) (D : G.Edge→ℤ) (H : ℂ→Set ℝ) (δ : ℝ) (P : ι→(ℂ→ℝ)→Prop)
    (order : MaterialTrackOrder G H δ) (A B : ℤ→ℝ)
    (aMono : StrictMonoOn A (integerWordWindow D (N+1)))
    (bMono : StrictMonoOn B (integerWordWindow D (N+1)))
    (apart : ∀ s∈integerWordWindow D (N+1), A s<B s)
    (sheets : ∀ s:integerWordWindow D (N+1),∀ i,
      Nonempty (RootedOriginalChartSheet G H δ P (A s) i) ∧ Nonempty (RootedOriginalChartSheet G H δ P (B s) i))
    (edges : ∀ s∈integerWordWindow D N,∀ e:G.Edge,∃ f g:C(unitInterval,ℝ),
      f 0=A s ∧ g 0=B s ∧ f 1=A (s+D e) ∧ g 1=B (s+D e) ∧
      ∀ t,f t∈H (G.loop e t) ∧ |f t|<δ ∧ g t∈H (G.loop e t) ∧ |g t|<δ) :
    Nonempty (MaterialWordCharts G N D H P) := by
  classical
  let L (s:integerWordWindow D (N+1)) (i:ι) := Classical.choice (sheets s i).1
  let U (s:integerWordWindow D (N+1)) (i:ι) := Classical.choice (sheets s i).2
  refine ⟨⟨fun s i=>(L s i).height, fun s i=>(U s i).height,
    fun s i=>(L s i).geometric, fun s i=>(U s i).geometric, ?_, ?_, ?_⟩⟩
  · intro s i z hz
    exact ⟨((L s i).on_disk z hz).1,((U s i).on_disk z hz).1,
      (L s i).ordered_throughout (U s i) order (apart s s.property) z hz⟩
  · intro i z hz
    exact ⟨fun {s t} lt=>(L s i).ordered_throughout (L t i) order (aMono s.property t.property lt) z hz,
      fun {s t} lt=>(U s i).ordered_throughout (U t i) order (bMono s.property t.property lt) z hz⟩
  · intro e s hs
    let x : integerWordWindow D (N+1) := ⟨s,integerWordWindow_mono D (Nat.le_succ N) hs⟩
    let y : integerWordWindow D (N+1) := ⟨s+D e,integerWordWindow_next D hs e⟩
    obtain ⟨f,g,f0,g0,f1,g1,all⟩:=edges s hs e
    exact ⟨RootedOriginalChartSheet.transport_across e (L x _) (L y _) order f f0 f1
        (fun t=>⟨(all t).1,(all t).2.1⟩),
      RootedOriginalChartSheet.transport_across e (U x _) (U y _) order g g0 g1
        (fun t=>⟨(all t).2.2.1,(all t).2.2.2⟩)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.assemble_material_word_charts
