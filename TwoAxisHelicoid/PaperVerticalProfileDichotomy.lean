import TwoAxisHelicoid.PaperHorizontalBlowdownBands
import TwoAxisHelicoid.PaperExchangeAxisCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

/-- The regular atlas and its actual curvature and avoidance properties on
one selected sequence. This names just the witnesses used by
`HasRegularHorizontalBlowdownsOn`. -/
def HasVerticalBlowdownLimit (s : PaperSurface) (a : ℕ→ℝ) : Prop :=
  ∃ (S L : Set E3) (l : Ultrafilter ℕ) (A : BlowdownRegularAtlas s a l S L),
    (l:Filter ℕ)≤atTop ∧
    (∀ x∉S, ∃ U∈𝓝 x, ∃ B:ℝ, ∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈U →
      surfaceCurvatureScale (fun z=>a n • s.position z) q≤B) ∧
    (∀ x∉L, ∃ U∈𝓝 x, ∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∉U) ∧
    ∀ x∈L, x∉blowdownCoordinateLine 2 → x∉S ∧
      (![1,0,0]:Fin 3→ℝ)∈A.tangentPlane x ∧ (![0,1,0]:Fin 3→ℝ)∈A.tangentPlane x

/-- A single sequence needs an axis only after passage to a subsequence.
Regular horizontal planes are requested when the singular axis is vertical. -/
def HasTwoAxisBlowdownAlternative (s : PaperSurface) : Prop :=
  ∀ a:ℕ→ℝ,(∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
    ∃ φ:ℕ→ℕ,StrictMono φ ∧
      (HasCoordinateBlowdownCurvature s (a ∘ φ) 0 ∨
       HasCoordinateBlowdownCurvature s (a ∘ φ) 2 ∧ HasVerticalBlowdownLimit s (a ∘ φ))

def ExtractsVerticalCurvature (s : PaperSurface) : Prop :=
  ∀ a:ℕ→ℝ,(∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ HasCoordinateBlowdownCurvature s (a ∘ φ) 2

theorem HasTwoAxisBlowdownAlternative.common {s:PaperSurface} (h:HasTwoAxisBlowdownAlternative s) :
    ∃ i : Fin 3, (∀ a:ℕ→ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
        ∀ j,HasCoordinateBlowdownCurvature s a j → j=i) ∧
      ∀ a:ℕ→ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
        ∃ φ:ℕ→ℕ,StrictMono φ ∧ HasCoordinateBlowdownCurvature s (a ∘ φ) i := by
  apply raw_blowdown_coordinate_axis_is_unique
  intro a ap lim
  obtain ⟨φ,sm,first | ⟨last,_⟩⟩ := h a ap lim
  · exact ⟨φ,0,sm,first⟩
  · exact ⟨φ,2,sm,last⟩

theorem HasTwoAxisBlowdownAlternative.regular_of_vertical {s:PaperSurface}
    (h:HasTwoAxisBlowdownAlternative s) (v:ExtractsVerticalCurvature s) :
    HasRegularHorizontalBlowdownsOn s (blowdownCoordinateLine 2)ᶜ := by
  obtain ⟨i,only,_⟩ := h.common
  let b := fun n:ℕ => 1/((n:ℝ)+1)
  have bp (n:ℕ) : 0<b n := by dsimp [b];positivity
  have bl : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ,sm,profile⟩ := v b bp bl
  have ei := only (b ∘ ψ) (fun n=>bp (ψ n)) (bl.comp sm.tendsto_atTop) 2 profile
  intro a ap lim
  obtain ⟨φ,strict,first | ⟨_,leaves⟩⟩ := h a ap lim
  · have impossible := only (a ∘ φ) (fun n=>ap (φ n)) (lim.comp strict.tendsto_atTop) 0 first
    exact False.elim ((by decide : (0:Fin 3)≠2) (impossible.trans ei.symm))
  · obtain ⟨S,L,l,A,top,reg,miss,flat⟩ := leaves
    exact ⟨φ,S,L,l,A,strict,top,reg,miss,flat⟩

/-- The geometric alternative, applied in the original axes and once in
the exchanged axes, chooses one fixed vertical direction for all scales.
No regular atlas has to be pushed across an isometry. -/
theorem select_vertical_regular_blowdowns_after_axis_exchange (s : PaperSurface)
    (h : HasTwoAxisBlowdownAlternative s)
    (hs : HasTwoAxisBlowdownAlternative (s.transport exchangeAxisFrame)) :
    (ExtractsVerticalCurvature s ∧ HasRegularHorizontalBlowdownsOn s (blowdownCoordinateLine 2)ᶜ) ∨
    (ExtractsVerticalCurvature (s.transport exchangeAxisFrame) ∧
      HasRegularHorizontalBlowdownsOn (s.transport exchangeAxisFrame) (blowdownCoordinateLine 2)ᶜ) := by
  obtain ⟨i,only,extract⟩ := h.common
  by_cases vertical : i=2
  · subst i
    exact Or.inl ⟨extract,h.regular_of_vertical extract⟩
  · have vx : ExtractsVerticalCurvature (s.transport exchangeAxisFrame) := by
      intro a ap lim
      obtain ⟨φ,sm,first | ⟨last,_⟩⟩ := h a ap lim
      · exact ⟨φ,sm,exchangeAxis_curvature_profile s (fun n=>ap (φ n)) first⟩
      · exact False.elim (vertical (only (a ∘ φ) (fun n=>ap (φ n)) (lim.comp sm.tendsto_atTop) 2 last).symm)
    exact Or.inr ⟨vx,hs.regular_of_vertical vx⟩

end TwoAxisHelicoid.Paper
