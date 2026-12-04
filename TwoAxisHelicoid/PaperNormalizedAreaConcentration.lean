import TwoAxisHelicoid.PaperSingleSheetShellInducedArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology MeasureTheory
open scoped ENNReal Topology

/-- Points at which the masses of every fixed neighborhood tend to infinity along the
same scale filter. -/
def areaConcentrationSet {E ι:Type*} [TopologicalSpace E] (m:ι→Set E→ℝ≥0∞) (l:Filter ι):Set E:=
  {x|∀U∈𝓝 x,Tendsto (fun j=>m j U) l (𝓝 ⊤)}

theorem areaConcentrationSet_closed {E ι:Type*} [TopologicalSpace E] (m:ι→Set E→ℝ≥0∞) (l:Filter ι):
    IsClosed (areaConcentrationSet m l):=by
  rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  change ¬(∀U∈𝓝 x,Tendsto (fun j=>m j U) l (𝓝 ⊤)) at hx
  push Not at hx
  obtain ⟨U,near,fail⟩:=hx
  obtain ⟨V,sub,op,inside⟩:=mem_nhds_iff.mp near
  apply mem_of_superset (op.mem_nhds inside)
  exact fun y hy h=>fail (h U (mem_of_superset (op.mem_nhds hy) sub))

theorem compact_unbounded_mass_meets_concentration_set {E ι:Type*} [TopologicalSpace E]
    (m:ι→Set E→ℝ≥0∞) (empty:∀j,m j ∅=0) (mono:∀j,Monotone (m j))
    (unions:∀ j U V,m j (U∪V) ≤ m j U+m j V) (l:Ultrafilter ι) {K:Set E} (compact:IsCompact K)
    (large:Tendsto (fun j=>m j K) (l:Filter ι) (𝓝 ⊤)):
    ∃x∈K,x∈areaConcentrationSet m (l:Filter ι):=by
  by_contra! avoid
  have one(x:E)(hx:x∈K):∃U∈𝓝 x,∃b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in (l:Filter ι),m j U≤b:=by
    have h:=avoid x hx
    change ¬(∀U∈𝓝 x,Tendsto (fun j=>m j U) (l:Filter ι) (𝓝 ⊤)) at h
    simp only [ENNReal.tendsto_nhds_top_iff_nat,not_forall] at h
    obtain ⟨U,near,n,no⟩:=h
    refine ⟨U,near,n,by simp,?_⟩
    apply (Ultrafilter.frequently_iff_eventually (f:=l)).mp
    simpa only [Filter.Frequently,not_le] using no
  obtain ⟨b,bt,bd⟩:=compact_uniform_mass_for_changing_measures m empty mono unions compact one
  obtain ⟨j,lw,hi⟩:=(bd.and (large.eventually (Ioi_mem_nhds bt))).exists
  exact (not_lt_of_ge lw) hi

/-- True unnormalized physical area of the preimage, multiplied by the square of the
Euclidean homothety; this evaluates sets in the common ambient blowdown coordinates. -/
def PaperSurface.rescaledPhysicalArea (s:PaperSurface) (a:ℕ→ℝ) (j:ℕ) (U:Set E3):ℝ≥0∞:=
  (ENNReal.ofReal (a j))^2*s.physicalRiemannianArea ((fun q=>a j • coordinateToEuclidean (s.position q)) ⁻¹' U)

theorem PaperSurface.compact_large_area_has_concentration_point (s:PaperSurface) (a:ℕ→ℝ) (l:Ultrafilter ℕ)
    {K:Set E3} (compact:IsCompact K) (large:Tendsto (fun j=>s.rescaledPhysicalArea a j K) (l:Filter ℕ) (𝓝 ⊤)):
    ∃x∈K,x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
  apply compact_unbounded_mass_meets_concentration_set (s.rescaledPhysicalArea a) (fun j=>by simp [PaperSurface.rescaledPhysicalArea])
    (fun j _ _ h=>mul_le_mul_of_nonneg_left (measure_mono (preimage_mono h)) bot_le) _ l compact large
  intro j U V
  dsimp only [PaperSurface.rescaledPhysicalArea]
  rw [preimage_union,←mul_add]
  exact mul_le_mul_of_nonneg_left (measure_union_le _ _) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.compact_large_area_has_concentration_point
