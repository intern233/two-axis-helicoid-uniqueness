import TwoAxisHelicoid.PaperCurveTraceCovectors

/-! Transversality is preserved by retaining the local trace of the two arcs at an
ordinary multiple point, independently of the reconnection or its parametrization. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

theorem crossing_determinant_of_compact_ordinary_trace
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (A : C(X,Y)) (p : Y) (c : Y→ℂ) (i j : ℝ→X) (s t : ℝ)
    (oi : IsOpenMap i) (oj : IsOpenMap j)
    (pi : A (i s)=p) (pj : A (j t)=p) (fiber : ∀ q,A q=p → q=i s ∨ q=j t)
    {v w : ℂ} (hv : HasDerivAt (fun x=>c (A (i x))) v s) (hw : HasDerivAt (fun x=>c (A (j x))) w t)
    (nzv : v≠0) (nzw : w≠0)
    (f g : ℝ→Y) (a b : ℝ) (fa : f a=p) (gb : g b=p)
    (cf : ContinuousAt f a) (cg : ContinuousAt g b)
    (traceF : ∀ᶠ x in 𝓝 a, f x∈range A) (traceG : ∀ᶠ x in 𝓝 b,g x∈range A)
    {v₀ w₀ : ℂ} (hf : HasDerivAt (c ∘ f) v₀ a) (hg : HasDerivAt (c ∘ g) w₀ b)
    (old : crossingDeterminant v₀ w₀≠0) : crossingDeterminant v w≠0 := by
  intro bad
  let L := spinTangentCovector v
  have vs : L v=0 := by change v.re*v.im-v.im*v.re=0;ring
  have ws : L w=0 := bad
  have close (ε : ℝ) (ep : 0<ε) : ∀ᶠ z in 𝓝 p,z∈range A → c z-c p∈spinSecantCone L ε := by
    apply compact_trace_eventually A p
    intro q hq
    have lift (k : ℝ→X) (r : ℝ) (u : ℂ) (op : IsOpenMap k) (atp : A (k r)=p)
        (du : HasDerivAt (fun s=>c (A (k s))) u r) (nz : u≠0) (hz : L u=0) :
        ∀ᶠ x in 𝓝 (k r),c (A x)-c p∈spinSecantCone L ε := by
      have E := spinSecants_eventually_in_cone du nz L hz ep
      change ∀ᶠ t in 𝓝 r,c (A (k t))-c (A (k r))∈spinSecantCone L ε at E
      rw [atp] at E
      have Im := op.image_mem_nhds E
      exact Filter.mem_of_superset Im (fun _ ⟨_,ht,eq⟩=>eq ▸ ht)
    rcases fiber q hq with rfl|rfl
    · exact lift i s v oi pi hv nzv vs
    · exact lift j t w oj pj hw nzw ws
  have ann (f : ℝ→Y) (a : ℝ) (u : ℂ) (base : f a=p) (cont : ContinuousAt f a)
      (tr : ∀ᶠ x in 𝓝 a,f x∈range A) (du : HasDerivAt (c ∘ f) u a) : L u=0 := by
    apply spinSecants_annihilate_velocity du
    intro ε ep
    have cp : Tendsto f (𝓝 a) (𝓝 p) := by rw [←base];exact cont
    have ev : ∀ᶠ x in 𝓝 a, f x∈range A → c (f x)-c p∈spinSecantCone L ε :=
      cp.eventually (close ε ep)
    filter_upwards [tr,ev] with t ht he
    change c (f t)-c (f a)∈spinSecantCone L ε
    rw [base]
    exact he ht
  exact old (spinTangentCovector_nontrivial nzv (ann f a v₀ fa cf traceF hf) (ann g b w₀ gb cg traceG hg))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.crossing_determinant_of_compact_ordinary_trace
