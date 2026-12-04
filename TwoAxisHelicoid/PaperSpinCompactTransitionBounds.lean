import TwoAxisHelicoid.PaperSpinChartNormalization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology
open scoped BigOperators

variable {P X I:Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace X] [T2Space X]
    [Finite I] {K:I→Type*} [∀ i,TopologicalSpace (K i)] [∀ i,CompactSpace (K i)]

/-- The locus of equal physical points in two extended closed coordinate disks
is compact, even when the ordinary open coordinate overlap is noncompact. -/
def spinClosedTransitionPairs (read:∀ i,P×K i→X) (i j:I) : Set (P×K i×K j) :=
  {s|read i (s.1,s.2.1)=read j (s.1,s.2.2)}

omit [Finite I] in
theorem spinClosedTransitionPairs_compact (read:∀ i,P×K i→X) (c:∀ i,Continuous (read i)) (i j:I) :
    IsCompact (spinClosedTransitionPairs read i j) :=
  (isClosed_eq ((c i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    ((c j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).isCompact

/-- One uniform transition bound for all times and all chart pairs. Division by
a marked-chart coordinate is used only on the closed equal-point locus of
distinct charts. -/
theorem spin_family_transition_bound (read:∀ i,P×K i→X) (c:∀ i,Continuous (read i))
    (pow:∀ i,P×K i→ℂ) (cp:∀ i,Continuous (pow i))
    (frame:∀ i j,P×K i×K j→ℂ)
    (cf:∀ i j,i≠j→ContinuousOn (frame i j) (spinClosedTransitionPairs read i j))
    (away:∀ i j,i≠j→∀ s∈spinClosedTransitionPairs read i j,pow j (s.1,s.2.2)≠0) :
    ∃ C:ℝ, 1≤C ∧ ∀ i j, i≠j→∀ s∈spinClosedTransitionPairs read i j,
      ‖pow i (s.1,s.2.1)/pow j (s.1,s.2.2)*frame i j s‖≤C := by
  classical
  let := Fintype.ofFinite I
  have pair (i j:I): ∃ b:ℝ,0≤b ∧ (i≠j→∀ s∈spinClosedTransitionPairs read i j,
      ‖pow i (s.1,s.2.1)/pow j (s.1,s.2.2)*frame i j s‖≤b) := by
    by_cases h:i=j
    · exact ⟨0,le_rfl,fun n=>(n h).elim⟩
    have num:= (cp i).comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd (X:=P) (Y:=K i×K j))))
    have den:= (cp j).comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd (X:=P) (Y:=K i×K j))))
    obtain ⟨b,bound⟩ := (spinClosedTransitionPairs_compact read c i j).exists_bound_of_continuousOn
      ((num.continuousOn.div den.continuousOn (away i j h)).mul (cf i j h))
    exact ⟨max 0 b,le_max_left ..,fun _ s hs=>(bound s hs).trans (le_max_right ..)⟩
  choose b pos h using pair
  let C:=1+∑ i,∑ j,b i j
  have nonneg:0≤∑ i,∑ j,b i j:=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>pos i j
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro i j neq s hs
  have row:b i j≤∑ j,b i j:=Finset.single_le_sum (fun j _=>pos i j) (Finset.mem_univ j)
  have total:(∑ j,b i j)≤∑ i,∑ j,b i j:=Finset.single_le_sum (fun i _=>Finset.sum_nonneg fun j _=>pos i j) (Finset.mem_univ i)
  exact (h i j neq s hs).trans (row.trans (total.trans (by dsimp [C];linarith)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_family_transition_bound
