import TwoAxisHelicoid.PaperMaterialDiskRoutes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped unitInterval

/-- The same original sheet is tracked from the root and continued over
the whole disk. The predicate records its geometric equation or jet bound. -/
structure RootedOriginalChartSheet {ι : Type*} {o : ℂ} {Ω : Set ℂ}
    (G : MaterialDiskRoutes ι o Ω) (H : ℂ→Set ℝ) (δ : ℝ)
    (P : ι→(ℂ→ℝ)→Prop) (b : ℝ) (i : ι) where
  route : C(unitInterval,ℝ)
  height : ℂ→ℝ
  start : route 0=b
  center : route 1=height (G.center i)
  on_route : ∀ t,route t∈H (G.root i t) ∧ |route t|<δ
  continuous_height : ContinuousOn height (G.disk i)
  on_disk : ∀ z∈G.disk i,height z∈H z ∧ |height z|<δ
  geometric : P i height

theorem uniform_rooted_original_chart_sheets {ι J : Type*} [Finite ι] {l : Filter J}
    {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω) (H : J→ℂ→Set ℝ)
    (P : J→ι→(ℂ→ℝ)→Prop) {η : ℝ} (ep : 0<η)
    (charts : ∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ i b,b∈H j (G.center i) → |b|<d →
      ∃ u:ℂ→ℝ,u (G.center i)=b ∧ ContinuousOn u (G.disk i) ∧ P j i u ∧
        ∀ z∈G.disk i,u z∈H j z ∧ |u z|<η)
    (paths : ∀ i,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈H j o,|b|<d →
      ∃ f:C(unitInterval,ℝ),f 0=b ∧ ∀ t,f t∈H j (G.root i t) ∧ |f t|<ε) :
    ∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈H j o,|b|<d → ∀ i,
      Nonempty (RootedOriginalChartSheet G (H j) η (P j) b i) := by
  obtain ⟨a,ap,chart⟩:=charts
  let Q (i:ι) (j:J) (d:ℝ):Prop:=∀ b∈H j o,|b|<d →
      ∃ f:C(unitInterval,ℝ),f 0=b ∧ ∀ t,f t∈H j (G.root i t) ∧ |f t| < min a η
  obtain ⟨d,dp,raw⟩:=finite_material_chart_threshold Q
    (fun _ _ _ _ he use b hb hs=>use b hb (hs.trans_le he))
    (fun i=>paths i (min a η) (lt_min ap ep))
  refine ⟨d,dp,?_⟩
  filter_upwards [raw,chart] with j trace extend
  intro b hb hs i
  obtain ⟨f,f0,along⟩:=trace i b hb hs
  have stop : f 1∈H j (G.center i) := by simpa using (along 1).1
  obtain ⟨u,atCenter,cu,good,all⟩:=extend i (f 1) stop ((along 1).2.trans_le (min_le_left _ _))
  exact ⟨⟨f,u,f0,atCenter.symm,
    fun t=>⟨(along t).1,(along t).2.trans_le (min_le_right _ _)⟩,cu,all,good⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_rooted_original_chart_sheets
