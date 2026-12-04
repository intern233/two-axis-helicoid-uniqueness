import TwoAxisHelicoid.PaperPhysicalGaussBoundary
import TwoAxisHelicoid.PaperHorizontalGaussFibers

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- On a closed Gauss patch, the finite boundary line leaves every
compact subset of the physical surface in both parameter directions. -/
theorem closed_gauss_branch_boundary_escapes {M : Type*} [TopologicalSpace M] {p : ℂ→M}
    (closed : IsClosedEmbedding (({z : ℂ | 0≤z.re}).domRestrict p)) (K : Set M) (ck : IsCompact K) :
    ∃ T : ℝ,∀ t : ℝ,T≤|t| → p (t*I)∉K := by
  let H := {z : ℂ | 0≤z.re}
  obtain ⟨R,bound⟩ := (closed.isCompact_preimage ck).exists_bound_of_continuousOn
    (continuous_subtype_val (p:=fun z : ℂ => z∈H)).continuousOn
  refine ⟨R+1,?_⟩
  intro t ht mem
  let z : H := ⟨(t:ℂ)*I,by simp [H]⟩
  have bd : ‖z.val‖≤R := bound z mem
  have val : ‖z.val‖=|t| := by simp [z]
  linarith

/-- Each of the two physical half-rays of a fixed horizontal level leaves
every compact set. Compactness of that level's bounded segments forces
their images in an injective height coordinate to be unbounded in
opposite directions. -/
theorem escaping_horizontal_arms_give_both_directions {M : Type*} [TopologicalSpace M]
    {W : M→ℂ} (cw : Continuous W) (inj : Function.Injective W) {c : ℝ}
    (ck : ∀ L : ℝ,IsCompact {x : M | (W x).re=c ∧ |(W x).im|≤L})
    {a b : ℝ→M} (ca : ContinuousOn a (Ici 0)) (cb : ContinuousOn b (Ici 0))
    (da : ∀ t∈Ici (0:ℝ),(W (a t)).re=c) (db : ∀ t∈Ici (0:ℝ),(W (b t)).re=c)
    (dis : Disjoint (a '' Ici 0) (b '' Ici 0))
    (ea : ∀ K : Set M,IsCompact K → ∃ t∈Ici (0:ℝ),a t∉K)
    (eb : ∀ K : Set M,IsCompact K → ∃ t∈Ici (0:ℝ),b t∉K) (L : ℝ) :
    (∃ x : M,(W x).re=c ∧ L<(W x).im) ∧ (∃ x : M,(W x).re=c ∧ (W x).im<L) := by
  let j (x : M) := (W x).im
  have sep : Disjoint ((j ∘ a) '' Ici 0) ((j ∘ b) '' Ici 0) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    have v : b t=a s := inj (Complex.ext ((db t ht).trans (da s hs).symm) eq)
    exact Set.disjoint_left.mp dis (mem_image_of_mem a hs) (v ▸ mem_image_of_mem b ht)
  have esc (d : ℝ→M) (dr : ∀ t∈Ici (0:ℝ),(W (d t)).re=c)
      (de : ∀ K : Set M,IsCompact K → ∃ t∈Ici (0:ℝ),d t∉K) (L : ℝ) :
      ∃ t : ℝ, 0≤t ∧ L < |(j ∘ d) t| := by
    obtain ⟨t,ht,e⟩ := de _ (ck L)
    exact ⟨t,ht,lt_of_not_ge (fun h => e ⟨dr t ht,h⟩)⟩
  have cj : Continuous j := continuous_im.comp cw
  obtain ⟨⟨hi,mhi,bhi⟩,⟨lo,mlo,blo⟩⟩ := horizontal_arms_give_both_directions
    (cj.comp_continuousOn ca) (cj.comp_continuousOn cb) sep (esc a da ea) (esc b db eb) L
  constructor
  · rcases mhi with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact ⟨a t,da t ht,bhi⟩
    · exact ⟨b t,db t ht,bhi⟩
  · rcases mlo with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact ⟨a t,da t ht,blo⟩
    · exact ⟨b t,db t ht,blo⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_gauss_branch_boundary_escapes
#print axioms TwoAxisHelicoid.Paper.escaping_horizontal_arms_give_both_directions
