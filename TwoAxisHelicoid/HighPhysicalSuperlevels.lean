import TwoAxisHelicoid.PaperHeightEndComponents
import TwoAxisHelicoid.MarkedExteriorComponent

/-! The upper-tail input for the order of the complex height can be derived
from high connected regular levels. This is a topological reduction; it does
not presume that all high noncompact physical height components coincide. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- A component of an open strict superlevel containing a point above d
must meet level d, provided b < d and the whole connected space has a point
at or below d. The proof requires no properness or openness of the height. -/
theorem upper_component_meets_level {M : Type*} [TopologicalSpace M]
    [LocallyConnectedSpace M] [PreconnectedSpace M] (h : M → ℝ) (ch : Continuous h)
    {b d : ℝ} (bd : b<d) {x low : M} (high : d<h x) (lower : h low≤d) :
    ∃ q∈connectedComponentIn {y : M | b<h y} x, h q=d := by
  let V : Set M := {y | b<h y}
  let G := connectedComponentIn V x
  have xg : x∈G := mem_connectedComponentIn (show x∈V from bd.trans high)
  have conn : IsPreconnected G := isPreconnected_connectedComponentIn
  by_contra! miss
  have values {y : M} (hy : y∈G) : d<h y := by
    by_contra! hy'
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value hy xg ch.continuousOn (show d∈Icc (h y) (h x) from ⟨hy',high.le⟩)
    exact miss q hq eq
  have closedRange : IsClosed {y : M | d≤h y} := isClosed_le continuous_const ch
  have bound : closure G⊆{y | d≤h y} := closure_minimal (fun _ hy => (values hy).le) closedRange
  have into : closure G⊆V := fun y hy => bd.trans_le (bound hy)
  have closed : IsClosed G := isClosed_of_closure_subset (conn.closure.subset_connectedComponentIn (subset_closure xg) into)
  have op : IsOpen V := isOpen_lt continuous_const ch
  have full : G=univ := (isClopen_iff.mp ⟨closed,op.connectedComponentIn⟩).resolve_left (nonempty_of_mem xg).ne_empty
  have mem : low∈G := full ▸ mem_univ _
  exact (values mem).not_ge lower

/-- Dense connected levels above B force every strict superlevel above B to
be preconnected. The scalar function need only be continuous. -/
theorem preconnected_superlevels_of_dense_connected_levels {M : Type*} [TopologicalSpace M]
    [LocallyConnectedSpace M] [PreconnectedSpace M] (h : M → ℝ) (ch : Continuous h)
    {B : ℝ} {low : M} (lower : h low≤B)
    (levels : ∀ b c : ℝ, B≤b → b<c → ∃ d∈Ioo b c, IsPreconnected (h ⁻¹' {d})) :
    ∀ b : ℝ, B≤b → IsPreconnected {x : M | b<h x} := by
  intro b Bb
  let V : Set M := {x | b<h x}
  change IsPreconnected V
  by_cases some : V.Nonempty
  · obtain ⟨x,hx⟩ := some
    have all (y : M) (hy : y∈V) : y∈connectedComponentIn V x := by
      obtain ⟨d,bracket,conn⟩ := levels b (min (h x) (h y)) Bb (lt_min hx hy)
      have lo := (lower.trans Bb).trans bracket.1.le
      obtain ⟨u,ux,hu⟩ := upper_component_meets_level h ch bracket.1 (bracket.2.trans_le (min_le_left _ _)) lo
      obtain ⟨v,vy,hv⟩ := upper_component_meets_level h ch bracket.1 (bracket.2.trans_le (min_le_right _ _)) lo
      have setSub : h ⁻¹' {d} ⊆ V := fun p hp => by change b<h p; rw [show h p=d from hp]; exact bracket.1
      have uv : v∈connectedComponentIn V u :=
        conn.subset_connectedComponentIn (show u∈h ⁻¹' {d} from hu) setSub (show v∈h ⁻¹' {d} from hv)
      have same : connectedComponentIn V y=connectedComponentIn V x :=
        (connectedComponentIn_eq vy).trans ((connectedComponentIn_eq uv).symm.trans (connectedComponentIn_eq ux).symm)
      exact same ▸ (mem_connectedComponentIn hy)
    have eq : V=connectedComponentIn V x := Subset.antisymm all (connectedComponentIn_subset _ _)
    rw [eq]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp some]; exact isPreconnected_empty

/-- If, except at countably many heights, noncompact components of a high
regular physical level are unique, *all* sufficiently high superlevels are
preconnected. Compact components are excluded using the existing compact
core theorem for the actual surface and frame. -/
theorem PaperSurface.high_superlevels_of_unique_noncompact_regular_component
    (s : PaperSurface) (F : HelicoidSpatialFrame) (D : Set ℝ) (count : D.Countable) (A : ℝ)
    (uniq : ∀ c : ℝ, A<c → c∉D →
      ∀ p q : (fun x : s.carrier => F.homeo (s.position x) 2) ⁻¹' {c},
        ¬IsCompact (connectedComponent p) → ¬IsCompact (connectedComponent q) →
        connectedComponent p=connectedComponent q) :
    ∃ B : ℝ, ∀ b : ℝ, B≤b → IsPreconnected {x : s.carrier | b<F.homeo (s.position x) 2} := by
  classical
  let h := fun x : s.carrier => F.homeo (s.position x) 2
  have ch : Continuous h := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier := s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨C,cc,control⟩ := s.compact_core_meets_compact_regular_height_components
  obtain ⟨D',count',meets⟩ := control F
  obtain ⟨bC,bound⟩ := cc.exists_bound_of_continuousOn ch.continuousOn
  let low : s.carrier := Classical.arbitrary _
  let B := max (h low) (max A bC)
  refine ⟨B,preconnected_superlevels_of_dense_connected_levels h ch (le_max_left _ _) ?_⟩
  intro b c Bb bc
  obtain ⟨d,avoid,bd⟩ := ((count.union count').dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr bc)
  have dD : d∉D := fun hd => avoid (Or.inl hd)
  have dD' : d∉D' := fun hd => avoid (Or.inr hd)
  have Ad : A<d := ((le_max_left A bC).trans ((le_max_right _ _).trans Bb)).trans_lt bd.1
  have Cd : bC<d := ((le_max_right A bC).trans ((le_max_right _ _).trans Bb)).trans_lt bd.1
  let T := h ⁻¹' {d}
  have noCompact (p : T) : ¬IsCompact (connectedComponent p) := by
    intro cp
    obtain ⟨q,_,inC⟩ := meets d dD' p cp
    have qd : h q.1=d := q.2
    have up : h q.1≤bC := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bound _ inC)
    exact Cd.not_ge (qd ▸ up)
  refine ⟨d,bd,?_⟩
  change IsPreconnected T
  by_cases ne : T.Nonempty
  · obtain ⟨x,hx⟩ := ne
    let p : T := ⟨x,hx⟩
    have full : connectedComponent p=univ := eq_univ_of_forall fun q => by
      rw [uniq d Ad dD p q (noCompact p) (noCompact q)]
      exact mem_connectedComponent
    have all : Subtype.val '' connectedComponent p=T := by rw [full,image_univ,Subtype.range_coe]
    rw [←all]
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  · rw [not_nonempty_iff_eq_empty.mp ne]; exact isPreconnected_empty

/-- Exact upper-tail signature consumed by 'pole_degree_one_of_connected_upper_tail'. -/
theorem PaperSurface.upper_tail_of_unique_noncompact_regular_component
    (s : PaperSurface) (F : HelicoidSpatialFrame) (D : Set ℝ) (count : D.Countable) (A : ℝ)
    (uniq : ∀ c : ℝ, A<c → c∉D →
      ∀ p q : (fun x : s.carrier => F.homeo (s.position x) 2) ⁻¹' {c},
        ¬IsCompact (connectedComponent p) → ¬IsCompact (connectedComponent q) →
        connectedComponent p=connectedComponent q) :
    ∀ b : ℝ, ∃ U : Set s.carrier, IsPreconnected U ∧ (∀ x∈U, b<F.homeo (s.position x) 2) ∧
      ∃ b' : ℝ, ∀ x, b'<F.homeo (s.position x) 2 → x∈U := by
  obtain ⟨B,a⟩ := s.high_superlevels_of_unique_noncompact_regular_component F D count A uniq
  intro b
  exact ⟨_,a (max B b) (le_max_left _ _),fun _ hx => (le_max_right _ _).trans_lt hx,max B b,fun _ hx => hx⟩

end TwoAxisHelicoid.Paper
