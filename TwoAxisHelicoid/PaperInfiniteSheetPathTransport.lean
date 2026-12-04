import TwoAxisHelicoid.PaperRawFullPathOriginalSheets
import TwoAxisHelicoid.PaperRawTransportOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval

/-- All finite cardinalities occur along one filter in every arbitrarily small height window. -/
def UnboundedHeightMultiplicity {ι:Type*} (l:Filter ι) (hit:ι→ℝ→Prop):Prop:=
  ∀ε:ℝ,0<ε→∀k:ℕ,∀ᶠ i in l,∃T:Finset ℝ,T.card=k ∧ ∀b∈T,|b|<ε ∧ hit i b

theorem unbounded_height_multiplicity_neg {ι:Type*} {l:Filter ι} {h:ι→ℝ→Prop}
    (many:UnboundedHeightMultiplicity l h):UnboundedHeightMultiplicity l (fun i b=>h i (-b)):=by
  classical
  intro ε ep k
  filter_upwards [many ε ep k] with i heights
  obtain ⟨T,count,hit⟩:=heights
  refine ⟨T.image Neg.neg,(Finset.card_image_of_injective _ neg_injective).trans count,?_⟩
  intro b mem
  obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp mem
  simpa only [abs_neg,neg_neg] using hit t tm

theorem unbounded_normal_fiber_orientation_independent {ι M:Type*} (Z:ι→M→E3) (l:Filter ι)
    (x u v:E3) (sign:u=v ∨ u= -v):
    UnboundedHeightMultiplicity l (fun i b=>x+b • u∈range (Z i)) ↔
    UnboundedHeightMultiplicity l (fun i b=>x+b • v∈range (Z i)):=by
  rcases sign with rfl|rfl
  · rfl
  · constructor <;> intro many
    · simpa only [neg_smul,smul_neg,neg_neg] using unbounded_height_multiplicity_neg many
    · simpa only [neg_smul,smul_neg,neg_neg] using unbounded_height_multiplicity_neg many

/-- Arbitrarily many finite real sheets persist along an entire path when every small seed
has a genuine lift and order is preserved in a uniform tube. -/
theorem unbounded_height_multiplicity_transported {ι:Type*} {l:Filter ι} (hit:ι→unitInterval→ℝ→Prop)
    (cont:∀ε>0,∃δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀b:ℝ,|b|<δ→hit i 0 b→
      ∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ hit i t (g t))
    (order:∃d:ℝ,0<d ∧ ∀ᶠ i in l,∀u v:C(unitInterval,ℝ),
      (∀t,|u t|<d ∧ |v t|<d)→(∀t,hit i t (u t))→(∀t,hit i t (v t))→u 0<v 0→∀t,u t<v t)
    (initial:UnboundedHeightMultiplicity l (fun i=>hit i 0)):
    ∀ε>0,∀k:ℕ,∀ᶠ i in l,∃F:Fin k→C(unitInterval,ℝ),
      (∀t,StrictMono (fun q=>F q t)) ∧ ∀q t,|F q t|<ε ∧ hit i t (F q t):=by
  classical
  obtain ⟨d,dp,preserve⟩:=order
  intro ε ep k
  let w:=min d ε
  obtain ⟨δ,δp,lifts⟩:=cont w (lt_min dp ep)
  filter_upwards [initial δ δp k,lifts,preserve] with i many lift ord
  obtain ⟨T,num,starts⟩:=many
  let e:=T.orderIsoOfFin num
  have select(q:Fin k):∃g:C(unitInterval,ℝ),g 0=e q ∧ ∀t,|g t|<w ∧ hit i t (g t):=
    lift _ (starts (e q) (e q).property).1 (starts (e q) (e q).property).2
  choose F origin range using select
  refine ⟨F,?_,fun q t=>⟨(range q t).1.trans_le (min_le_right _ _),(range q t).2⟩⟩
  intro t j k h
  apply ord (F j) (F k) (fun t=>⟨(range j t).1.trans_le (min_le_left _ _),(range k t).1.trans_le (min_le_left _ _)⟩)
    (fun t=>(range j t).2) (fun t=>(range k t).2) _ t
  rw [origin,origin]
  exact e.strictMono h

theorem unbounded_height_multiplicity_at_path_point {ι:Type*} {l:Filter ι} (hit:ι→unitInterval→ℝ→Prop)
    (paths:∀ε>0,∀k:ℕ,∀ᶠ i in l,∃F:Fin k→C(unitInterval,ℝ),
      (∀t,StrictMono (fun q=>F q t)) ∧ ∀q t,|F q t|<ε ∧ hit i t (F q t))
    (t:unitInterval):UnboundedHeightMultiplicity l (fun i=>hit i t):=by
  classical
  intro ε ep k
  filter_upwards [paths ε ep k] with i all
  obtain ⟨F,one,h⟩:=all
  let ev:=fun j:Fin k=>F j t
  refine ⟨Finset.univ.image ev,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (one t).injective];simp
  · intro b hb;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb;exact h j t
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unbounded_height_multiplicity_transported
