import TwoAxisHelicoid.PaperSpinAnyMorseSlabParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle
open scoped Topology ContDiff Manifold BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_realized_regular_slab_iff {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) {a b:ℝ} (ab:a≤b)
    (compact:IsCompact (f ⁻¹' Icc a b)) (regular:∀y,f y∈Icc a b→spinSurfaceRegularAt f y) (z:ZMod 2):
    spinRealizedOn E μ sq (f ⁻¹' {a}) z ↔ spinRealizedOn E μ sq (f ⁻¹' {b}) z :=by
  have move {x y:ℝ} (xh:x∈Icc a b) (yh:y∈Icc a b) (m:spinRealizedOn E μ sq (f ⁻¹' {x}) z):
      spinRealizedOn E μ sq (f ⁻¹' {y}) z :=by
    obtain ⟨J,fj,u,apart,cover,v⟩:=m
    obtain ⟨w,aw,cw,vw⟩:=spin_compact_regular_slab_preserves_spin E μ sq sf compact regular xh yh u apart cover
    refine ⟨J,fj,w,aw,cw,?_⟩
    rw [←v];exact Finset.sum_congr rfl (fun j _=>vw j)
  exact ⟨move (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab),move (right_mem_Icc.mpr ab) (left_mem_Icc.mpr ab)⟩

theorem spin_compact_simple_morse_sweep {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) {a b:ℝ} (ab:a≤b)
    (compact:IsCompact (f ⁻¹' Icc a b)) (morse:∀y,f y∈Icc a b→spinSurfaceMorseAt f y)
    (critical:(f ⁻¹' Icc a b ∩ {y | ¬spinSurfaceRegularAt f y}).Finite)
    (distinct:InjOn f (f ⁻¹' Icc a b ∩ {y | ¬spinSurfaceRegularAt f y}))
    (ra:∀y,f y=a→spinSurfaceRegularAt f y) (rb:∀y,f y=b→spinSurfaceRegularAt f y) (z:ZMod 2):
    spinRealizedOn E μ sq (f ⁻¹' {a}) z ↔ spinRealizedOn E μ sq (f ⁻¹' {b}) z :=by
  classical
  let C:= f ⁻¹' Icc a b ∩ {y | ¬spinSurfaceRegularAt f y}
  let D:Finset ℝ:=(critical.image f).toFinset
  have crit (h:ℝ):h∈D ↔ ∃y∈C,f y=h:=by exact (critical.image f).mem_toFinset
  have ca:a∉D:=by rintro ha;obtain ⟨y,hy,h⟩:=(crit _).mp ha;exact hy.2 (ra y h)
  have cb:b∉D:=by rintro hb;obtain ⟨y,hy,h⟩:=(crit _).mp hb;exact hy.2 (rb y h)
  have compactBand {l r:ℝ} (sub:Icc l r⊆Icc a b):IsCompact (f ⁻¹' Icc l r):=
    compact.of_isClosed_subset (isClosed_Icc.preimage sf.continuous) (preimage_mono sub)
  apply spin_propagate_across_finite_heights (fun h=>spinRealizedOn E μ sq (f ⁻¹' {h}) z) D ab ca cb
  · intro l r hl hr lr avoid
    have sub:Icc l r⊆Icc a b:=Icc_subset_Icc hl.1 hr.2
    apply spin_realized_regular_slab_iff E μ sq sf lr (compactBand sub) _ z
    intro y hy
    by_contra notreg
    exact avoid (f y) ((crit _).mpr ⟨y,⟨sub hy,notreg⟩,rfl⟩) hy
  · intro h hd hr
    obtain ⟨p,pc,fp⟩:=(crit h).mp hd
    obtain ⟨r,rp,isol⟩:=spin_isolate_finite_height D h
    let η:=min r (min (h-a) (b-h))
    have pos:0<η:=lt_min rp (lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2))
    have bound:η≤r ∧ η≤h-a ∧ η≤b-h:=⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..)⟩
    have sub:Icc (f p-η) (f p+η)⊆Icc a b:=by rw [fp];rintro t ⟨ht,ht'⟩;constructor <;> linarith [bound.2.1,bound.2.2]
    have reg (y:Y) (hy:f y∈Icc (f p-η) (f p+η)) (ne:y≠p):spinSurfaceRegularAt f y:=by
      by_contra bad
      have yc:y∈C:=⟨sub hy,bad⟩
      have yR:f y∈Icc (h-r) (h+r):=⟨by linarith [hy.1,bound.1],by linarith [hy.2,bound.1]⟩
      have same:=isol (f y) ((crit _).mpr ⟨y,yc,rfl⟩) yR
      exact ne (distinct yc pc (same.trans fp.symm))
    obtain ⟨δ,dp,maintain⟩:=spin_single_morse_critical_height_preserves_total E μ sq sf pc.2 (morse p pc.1) pos (compactBand sub) reg
    rw [fp] at maintain
    exact ⟨δ,dp,fun e he=>maintain e he z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_simple_morse_sweep
