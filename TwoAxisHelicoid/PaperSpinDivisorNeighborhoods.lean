import TwoAxisHelicoid.PaperSpinTwoChartCanonicalSquare

set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]

/-- Finitely many pairwise-disjoint disk neighborhoods, constructed inside
prescribed holomorphic coordinate neighborhoods of a divisor's support. -/
structure SpinDivisorNeighborhoods (M : Finset Y)
    (c : M→OpenPartialHomeomorph Y ℂ) where
  sets : M→Set Y
  opens : ∀ a,IsOpen (sets a)
  center : ∀ a,(a:Y)∈sets a
  contained : ∀ a,sets a⊆(c a).source
  separate : Pairwise (Disjoint on sets)

theorem spinDivisor_disjoint_neighborhoods (M : Finset Y) (c : M→OpenPartialHomeomorph Y ℂ)
    (W : M→Set Y) (nh : ∀ a : M,W a∈𝓝 (a:Y)) (hc : ∀ a : M,(a:Y)∈(c a).source) :
    ∃ N : SpinDivisorNeighborhoods M c,∀ a,N.sets a⊆W a := by
  obtain ⟨T,hT,disj⟩ := M.finite_toSet.t2_separation
  choose O sub op mem using fun a=>mem_nhds_iff.mp (nh a)
  let V := fun a : M=>(T (a:Y)∩O a)∩(c a).source
  refine ⟨{ sets := V
            opens := fun a=>((hT a).2.inter (op a)).inter (c a).open_source
            center := fun a=>⟨⟨(hT a).1,mem a⟩,hc a⟩
            contained := fun _=>inter_subset_right
            separate := ?_ },fun a x hx=>sub a hx.1.2⟩
  intro a b ne
  exact (disj a.property b.property (fun eq=>ne (Subtype.ext eq))).mono
    (fun _ hx=>hx.1.1) (fun _ hx=>hx.1.1)

namespace SpinDivisorNeighborhoods
variable {M : Finset Y} {c : M→OpenPartialHomeomorph Y ℂ} (N : SpinDivisorNeighborhoods M c)

def patch (x : Y) : Option M := open Classical in
  if h : ∃ a,x∈N.sets a then some h.choose else none

theorem patch_eq {x : Y} (a : M) (hx : x∈N.sets a) : N.patch x=some a := by
  classical
  let h : ∃ a,x∈N.sets a := ⟨a,hx⟩
  rw [patch,dite_eq_left h]
  congr 1
  by_contra ne
  exact Set.disjoint_left.mp (N.separate ne) h.choose_spec hx

def localValue {F : Type*} (outside : F) (v : M→Y→F) (x : Y) : F := (N.patch x).elim outside (fun a=>v a x)

theorem localValue_on {F : Type*} (outside : F) (v : M→Y→F) (a : M) {x : Y} (hx : x∈N.sets a) :
    N.localValue outside v x=v a x := by simp [localValue,N.patch_eq a hx]

/-- The transition of the genuine divisor line is the indicated integral
power of a local parameter, allowing negative multiplicities. -/
def overlap (k : M→ℤ) (chart : ∀ a,c a∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (zero : ∀ a : M,c a (a:Y)=0) : SpinDivisorOverlap Y where
  U := (M : Set Y)ᶜ
  V := ⋃ a,N.sets a
  openU := M.finite_toSet.isClosed.isOpen_compl
  openV := isOpen_iUnion N.opens
  cover x := by
    classical
    by_cases hx : x∈M
    · exact Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,N.center _⟩)
    · exact Or.inl hx
  t := N.localValue 1 (fun a x=>(c a x)^(k a))
  nonzero x hx := by
    obtain ⟨a,h⟩ := mem_iUnion.mp hx.2
    rw [N.localValue_on _ _ a h]
    apply zpow_ne_zero
    intro van
    exact hx.1 (((c a).injOn (N.contained a h) (N.contained a (N.center a))
      (van.trans (zero a).symm)) ▸ a.property)
  holomorphic := by
    intro x hx
    obtain ⟨a,h⟩ := mem_iUnion.mp hx.2
    have q := contMDiffAt_of_mem_maximalAtlas (chart a) (N.contained a h)
    have nz : c a x≠0 := by
      intro van
      exact hx.1 (((c a).injOn (N.contained a h) (N.contained a (N.center a))
        (van.trans (zero a).symm)) ▸ a.property)
    have power : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y=>(c a y)^(k a)) x := by
      cases k a with
      | ofNat n => exact q.pow n
      | negSucc n => exact (q.pow (n+1)).inv₀ (pow_ne_zero _ nz)
    apply ContMDiffAt.contMDiffWithinAt
    apply power.congr_of_eventuallyEq
    filter_upwards [(N.opens a).mem_nhds h] with y hy
    exact N.localValue_on _ _ a hy

end SpinDivisorNeighborhoods
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDivisor_disjoint_neighborhoods
#print axioms TwoAxisHelicoid.Paper.SpinDivisorNeighborhoods.patch_eq
#print axioms TwoAxisHelicoid.Paper.SpinDivisorNeighborhoods.overlap
