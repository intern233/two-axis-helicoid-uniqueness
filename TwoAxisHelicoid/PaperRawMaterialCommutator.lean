import TwoAxisHelicoid.PaperRawLoopRankTranslations
import TwoAxisHelicoid.PaperRawFullPathOriginalSheets
import TwoAxisHelicoid.PaperTwoPathCommutatorLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- Actual sheet lifting on a raw blowdown kills commutators of any two
based parameter loops near the regular leaf: traveling first along either
loop and then along the other reaches exactly the same original height.
Every underlying path stays arbitrarily close to that leaf. -/
theorem BlowdownRegularAtlas.actual_material_sheet_commutator_closes
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ o:ℂ,∀ α β:C(unitInterval,ℂ), α 0=o → α 1=o → β 0=o → β 1=o →
        (∀ t,α t∈Ω) → (∀ t,β t∈Ω) → ∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in (l:Filter ℕ),
          let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
          let hit:=fun (γ:C(unitInterval,ℂ)) (g:C(unitInterval,ℝ))=>∀ t,X (γ t)+g t • V (γ t)∈range Z
          ∀ b:ℝ,X o+b • V o∈range Z → |b|<d →
            ∃ u v k h:C(unitInterval,ℝ),u 0=b ∧ v 0=b ∧ k 0=u 1 ∧ h 0=v 1 ∧ k 1=h 1 ∧
              hit α u ∧ hit β v ∧ hit β k ∧ hit α h ∧
              ∀ t,|u t|<ε ∧ |v t|<ε ∧ |k t|<ε ∧ |h t|<ε := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom o α β a0 a1 b0 b1 inA inB
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let Z:=fun (j:ℕ) (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  let H:=fun j z=>{b:ℝ|X z+b • V z∈range (Z j)}
  let K:=range α∪range β
  have kc:IsCompact K:=(isCompact_range α.continuous).union (isCompact_range β.continuous)
  have sub:K⊆Ω:=union_subset (range_subset_iff.mpr inA) (range_subset_iff.mpr inB)
  have ok:o∈K:=Or.inl ⟨0,a0⟩
  obtain ⟨r,rp,ranks⟩:=A.all_small_based_returns_act_by_rank_translation hN_cont hN_unit hN_perp hfiner regular hits outside
    reg F Ω op sf geom K kc sub o ok
  let hit:=fun (γ:C(unitInterval,ℂ)) (j:ℕ) (g:C(unitInterval,ℝ))=>∀ t,g t∈H j (γ t)
  have ends (γ:C(unitInterval,ℂ)) (at0:γ 0=o) (at1:γ 1=o) (j:ℕ) (g:C(unitInterval,ℝ)) (ok:hit γ j g) :
      g 0∈H j o ∧ g 1∈H j o := ⟨by simpa only [at0] using ok 0,by simpa only [at1] using ok 1⟩
  have lifts (γ:C(unitInterval,ℂ)) (at0:γ 0=o) (inside:∀ t,γ t∈Ω) (ε:ℝ) (ep:0<ε) :
      ∃ d:ℝ,0<d ∧ ∀ᶠ j in (l:Filter ℕ),∀ b∈H j o,|b|<d →
        ∃ g:C(unitInterval,ℝ),g 0=b ∧ hit γ j g ∧ ∀ t,|g t|<ε := by
    obtain ⟨d,dp,actual⟩:=A.original_sheets_continue_along_any_path hN_cont hN_unit hN_perp hfiner regular hits outside
      reg F Ω op sf geom γ inside ε ep
    refine ⟨d,dp,actual.mono ?_⟩
    intro j step b bh small
    obtain ⟨g,start,all⟩:=step b small (at0 ▸ bh)
    exact ⟨g,start,fun t=>(all t).2,fun t=>(all t).1⟩
  apply two_based_paths_have_closing_square (fun j=>H j o) (hit α) (hit β) (ends _ a0 a1) (ends _ b0 b1)
    (lifts _ a0 inA) (lifts _ b0 inB) rp
  filter_upwards [ranks] with j h
  obtain ⟨rank,strict,translate⟩:=h
  obtain ⟨d,p⟩:=translate α a0 a1 (fun t=>Or.inl (mem_range_self t))
  obtain ⟨e,q⟩:=translate β b0 b1 (fun t=>Or.inr (mem_range_self t))
  exact ⟨rank,strict.injOn,d,e,fun g hg gs=>p g (fun t=>⟨abs_le.mp (gs t).le,hg t⟩),
    fun g hg gs=>q g (fun t=>⟨abs_le.mp (gs t).le,hg t⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_material_sheet_commutator_closes
