import TwoAxisHelicoid.PaperSpinClosedWindowPoints
import TwoAxisHelicoid.PaperSpinTimeFiberCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Bundle Topology
open scoped Topology ContDiff Manifold Bundle SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 850000
variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    {S:SpinMarkedHolomorphicCover F} {mark:X} {p:Icc (0:ℝ) 1}
    {B:SpinFinitePhysicalWindow S.patch mark p.1} {T:SpinClosedTimeWindow p B.time}
variable {E:X→Type*} [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] {μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)}
    {A:SpinHolomorphicAtlas E μ} (G:SpinPhysicalWindowGauges S B T E μ A)

def spinWindowPower (B:SpinFinitePhysicalWindow S.patch mark p.1) (T:SpinClosedTimeWindow p B.time)
    (n:ℕ) (i:B.index) (v:Icc T.l T.u × spinWindowDisk S B i) : ℂ := by
  classical
  exact if i=spinWindowMarkedIndex B then v.2.1^n else 1

omit [ChartedSpace ℂ X] [IsManifold Cp ω X] in
theorem spinWindowPower_continuous (n:ℕ) (i:B.index) : Continuous (spinWindowPower B T n i) := by
  classical
  change Continuous (fun (v : Icc T.l T.u × spinWindowDisk S B i) => if i=spinWindowMarkedIndex B then v.2.1^n else 1)
  by_cases h:i=spinWindowMarkedIndex B
  · simp only [h,ite_true]
    fun_prop
  · simp only [h,ite_false]
    exact continuous_const

omit [ChartedSpace ℂ X] [IsManifold Cp ω X] in
theorem spinWindowPower_ne_on_overlap (avoid:∀ x,x≠mark→mark∉(S.patch x).src.source)
    (n:ℕ) (i j:B.index) (ne:i≠j) (v:Icc T.l T.u × spinWindowDisk S B i × spinWindowDisk S B j)
    (same:v∈spinClosedTransitionPairs (spinClosedWindowPoint B T) i j) : spinWindowPower B T n j (v.1,v.2.2)≠0 := by
  classical
  by_cases h:j=spinWindowMarkedIndex B
  · subst j
    simp only [spinWindowPower,ite_true,ne_eq]
    apply pow_ne_zero
    intro z
    have iref:=spinClosedWindowPoint_in_source B T i (v.1,v.2.1)
    have hpoint:spinClosedWindowPoint B T (spinWindowMarkedIndex B) (v.1,v.2.2)=mark:=by
      have zero:0∈spinWindowDisk S B (spinWindowMarkedIndex B):=z ▸ v.2.2.2
      have eq:v.2.2=⟨0,zero⟩:=Subtype.ext z
      rw [eq]
      exact spinClosedWindowPoint_zero B T _ _ zero
    have eq:spinClosedWindowPoint B T i (v.1,v.2.1)=mark := Eq.trans same hpoint
    rw [eq] at iref
    exact avoid i.1 (fun e=>ne (Subtype.ext e)) iref
  · simp [spinWindowPower,h]

def SpinPhysicalWindowGauges.closedFrame (i j:B.index) (v:Icc T.l T.u × spinWindowDisk S B i × spinWindowDisk S B j) : ℂ := by
  let := A.fb
  let := A.vb
  let x:=spinClosedWindowPoint B T i (v.1,v.2.1)
  exact G.scale j (v.1,v.2.2)/G.scale i (v.1,v.2.1) * spinReferenceReading E i.1 x ((spinReferenceReading E j.1 x).symm 1)

theorem SpinPhysicalWindowGauges.closedFrame_continuous
    (inRef:letI:=A.fb; ∀ j,(S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet) (i j:B.index) :
    ContinuousOn (G.closedFrame i j) (spinClosedTransitionPairs (spinClosedWindowPoint B T) i j) := by
  let := A.fb
  let := A.vb
  let := A.ha
  let P:=Icc T.l T.u × spinWindowDisk S B i × spinWindowDisk S B j
  let left (s:P):=(s.1,s.2.1)
  let right (s:P):=(s.1,s.2.2)
  have cl:Continuous left:=continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cr:Continuous right:=continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have xmap:= (spinClosedWindowPoint_continuous B T i).comp cl
  have base:= (spin_reference_transition_continuous E i.1 j.1).comp xmap.continuousOn (s:=spinClosedTransitionPairs (spinClosedWindowPoint B T) i j) (by
    intro s hs
    have eq:spinClosedWindowPoint B T i (left s)=spinClosedWindowPoint B T j (right s):=hs
    refine ⟨inRef _ (spinClosedWindowPoint_in_source B T i (left s)),?_⟩
    change spinClosedWindowPoint B T i (left s)∈_
    rw [eq]
    exact inRef _ (spinClosedWindowPoint_in_source B T j (right s)))
  exact (((G.scale j).continuous.comp cr).div ((G.scale i).continuous.comp cl) (fun v=>G.nonzero i (left v))).continuousOn.mul base

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinWindowPower_ne_on_overlap
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.closedFrame_continuous
