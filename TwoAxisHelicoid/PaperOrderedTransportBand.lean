import TwoAxisHelicoid.OrderedProperCover
import TwoAxisHelicoid.ProperLocalCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Function Topology
open scoped Topology

/-- Following a continuous section of an étale projection is an open
condition on material sheets. This also applies at the boundary of a
closed interval of sheet heights. -/
theorem ordered_transport_section_is_open {E B:Type*} [TopologicalSpace E] [TopologicalSpace B]
    {f:E→B} (loc:IsLocalHomeomorph f) {g:B→E} (cg:Continuous g) (sect:RightInverse g f) :
    IsOpen {p:E | p=g (f p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change p=g (f p) at hp
  obtain ⟨e,ep,eq⟩:=loc p
  have same : g (f p)∈e.source := hp ▸ ep
  filter_upwards [e.open_source.mem_nhds ep,
    (cg.comp loc.continuous).continuousAt (e.open_source.mem_nhds same)] with q qe gqe
  apply e.injOn qe gqe
  rw [←eq]
  exact (sect (f q)).symm

/-- In a real ordered étale family the closed interval bounded by two
continuous material sections is itself an open and closed union of sheets.
No uniform separation or a priori constancy of fiber cardinality is needed. -/
theorem ordered_transport_band_is_clopen {E B:Type*} [TopologicalSpace E] [TopologicalSpace B]
    {f:E→B} (loc:IsLocalHomeomorph f) {h:E→ℝ} (ch:Continuous h)
    (sep:∀ p q,f p=f q → h p=h q → p=q) {u v:B→E}
    (cu:Continuous u) (cv:Continuous v) (ru:RightInverse u f) (rv:RightInverse v f) :
    IsClopen {p:E | h (u (f p))≤h p ∧ h p≤h (v (f p))} := by
  have cf:=loc.continuous
  have side {g:B→E} (cg:Continuous g) (rg:RightInverse g f) {j:E→ℝ} (cj:Continuous j)
      (sj:∀ p q,f p=f q → j p=j q → p=q) : IsOpen {p:E|j (g (f p))≤j p} := by
    have eq : {p:E|j (g (f p))≤j p}={p:E|j (g (f p))<j p}∪{p:E|p=g (f p)} := by
      ext p
      change (j (g (f p))≤j p) ↔ (j (g (f p))<j p ∨ p=g (f p))
      constructor
      · intro hp
        rcases lt_or_eq_of_le hp with lt|equal
        · exact Or.inl lt
        · exact Or.inr (sj p (g (f p)) (rg _).symm equal.symm)
      · rintro (small|same)
        · exact le_of_lt small
        · exact le_of_eq (congrArg j (show p=g (f p) from same)).symm
    rw [eq]
    exact (isOpen_lt (cj.comp (cg.comp cf)) cj).union (ordered_transport_section_is_open loc cg rg)
  refine ⟨(isClosed_le (ch.comp (cu.comp cf)) ch).inter (isClosed_le ch (ch.comp (cv.comp cf))),?_⟩
  have up : IsOpen {p:E|h p≤h (v (f p))} := by
    simpa only [Pi.neg_apply,neg_le_neg_iff] using
      side cv rv ch.neg (fun p q eq hq=>sep p q eq (neg_injective hq))
  exact (side cu ru ch sep).inter up
end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.ordered_transport_section_is_open
#print axioms TwoAxisHelicoid.Paper.ordered_transport_band_is_clopen
