module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

public section
namespace TwoAxisHelicoid
open Set Topology

/-- The inverse of a strictly increasing compact interval row is jointly
continuous over any compact Hausdorff parameter set, even when a
varying target meets an endpoint. -/
theorem compact_parameter_level_graph {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (compact : IsCompact K) {a b : ℝ} (ab : a≤b)
    {f : ℝ × X → ℝ} (cf : ContinuousOn f (Icc a b ×ˢ K))
    (mono : ∀ y∈K, StrictMonoOn (fun t => f (t,y)) (Icc a b))
    {s : X → ℝ} (cs : ContinuousOn s K)
    (range : ∀ y∈K, f (a,y)≤s y ∧ s y≤f (b,y)) :
    ∃ g : X → ℝ, ContinuousOn g K ∧ ∀ y∈K, g y∈Icc a b ∧ f (g y,y)=s y := by
  classical
  let P := Icc a b ×ˢ K
  let E (p : P) := (f p.1,p.1.2)
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_Icc.prod compact)
  have cE : Continuous E := (continuousOn_iff_continuous_domRestrict.mp cf).prodMk
    (continuous_snd.comp continuous_subtype_val)
  have one : Function.Injective E := by
    intro p q eq
    have hy := congrArg Prod.snd eq
    have h := congrArg Prod.fst eq
    change p.1.2=q.1.2 at hy
    change f (p.1.1,p.1.2)=f (q.1.1,q.1.2) at h
    rw [←hy] at h
    exact Subtype.ext (Prod.ext ((mono _ p.2.2).injOn p.2.1 q.2.1 h) hy)
  have root (y : X) (hy : y∈K) : ∃ t∈Icc a b, f (t,y)=s y := by
    have c : ContinuousOn (fun t => f (t,y)) (Icc a b) := cf.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hy⟩)
    exact intermediate_value_Icc ab c (range y hy)
  let g (y : X) := if h : y∈K then (root y h).choose else 0
  have valid (y : X) (hy : y∈K) : g y∈Icc a b ∧ f (g y,y)=s y := by
    simpa only [g,dite_eq_left hy] using (root y hy).choose_spec
  let lift (y : K) : P := ⟨(g y.1,y.1),(valid _ y.2).1,y.2⟩
  have eql : E ∘ lift=fun y : K => (s y.1,y.1) := funext fun y => Prod.ext (valid _ y.2).2 rfl
  have cl : Continuous lift := (cE.isClosedEmbedding one).isEmbedding.isInducing.continuous_iff.mpr (by
    rw [eql]
    exact (continuousOn_iff_continuous_domRestrict.mp cs).prodMk continuous_subtype_val)
  exact ⟨g,continuousOn_iff_continuous_domRestrict.mpr
    (continuous_fst.comp (continuous_subtype_val.comp cl)),valid⟩

end TwoAxisHelicoid
