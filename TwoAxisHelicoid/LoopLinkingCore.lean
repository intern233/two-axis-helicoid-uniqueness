import TwoAxisHelicoid.TubeDiskCrossing

/-!
Linking ⇒ crossing in space (`loop_linked_meets_disk`).

**The notion.** A loop `γ : S¹ → ℝ³` is *linked* with a set `Z ⊆ ℝ³`
(`LoopLinkingLinked γ Z`) when some continuous `f : ℝ³ → ℂ` vanishing only on
`Z` winds a nonzero number of times along `γ`. For a straight line `Z`, `f`
is a linear projection along the line (the existing `tube_disk_meets_fiber`);
for a closed polygon `Z`, `f` is the solid-angle field `loopLinkingField`
(LoopLinkingPolygon), and its winding along `γ` is the classical linking
number. The notion is equivalent to `[γ] ≠ 0` in `H₁(ℝ³ \ Z)` modulo torsion,
detected by a map to the circle; it needs no 2-dimensional degree theory.

**The lemma.** If the boundary loop of a continuous disk map is linked with
`Z`, the disk meets `Z`: otherwise `f ∘ Q` is a nonvanishing disk map whose
boundary loop winds nontrivially, contradicting `tube_disk_covers_winding_point`
(TubeDiskCrossing). For a disk whose trace is a weakly monotone once-around
reparametrization of `γ` (every Morrey disk, `IsMorreyDisk.trace`) the winding
changes only by the degree `±1` of the reparametrization
(`tube_weaklyMonotone_degree`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- A loop in space is linked with a set `Z` when some continuous complex
function vanishing only on `Z` winds a nonzero number of times along it. -/
def LoopLinkingLinked (γ : OrientationCircle → 𝔼) (Z : Set 𝔼) : Prop :=
  ∃ f : 𝔼 → ℂ,Continuous f ∧ (∀ x,f x=0 → x∈Z) ∧
    ∃ n : ℤ,n≠0 ∧ HasOrientationCircleDegree (fun θ => planeOrientationDirection (f (γ θ))) n

theorem LoopLinkingLinked.mono {γ : OrientationCircle → 𝔼} {Z Z' : Set 𝔼}
    (h : LoopLinkingLinked γ Z) (sub : Z⊆Z') : LoopLinkingLinked γ Z' := by
  obtain ⟨f,hf,zero,n,hn,deg⟩ := h
  exact ⟨f,hf,fun x hx => sub (zero x hx),n,hn,deg⟩

/-- The straight-line case (`tube_disk_meets_fiber`) is an instance: a loop
whose projection along a line winds nontrivially around the projection of the
line is linked with the line. -/
theorem loop_linking_linked_of_projection {γ : OrientationCircle → 𝔼} (π : 𝔼 →L[ℝ] ℂ) (a : 𝔼)
    {n : ℤ} (hn : n≠0)
    (degree : HasOrientationCircleDegree (fun θ => planeOrientationDirection (π (γ θ)-π a)) n) :
    LoopLinkingLinked γ {x | π x=π a} :=
  ⟨fun x => π x-π a,π.continuous.sub continuous_const,fun _ hx => sub_eq_zero.mp hx,n,hn,degree⟩

/-- **Linking ⇒ crossing.** A continuous disk map whose boundary loop is
linked with `Z` meets `Z`. -/
theorem loop_linked_meets_disk (Q : C(closedBall (0:ℂ) 1,𝔼))
    (b : C(OrientationCircle,closedBall (0:ℂ) 1)) {Z : Set 𝔼}
    (linked : LoopLinkingLinked (fun θ => Q (b θ)) Z) : ∃ z,Q z∈Z := by
  obtain ⟨f,hf,zero,n,hn,deg⟩ := linked
  obtain ⟨z,hz⟩ := tube_disk_covers_winding_point ⟨fun z => f (Q z),hf.comp Q.continuous⟩ b hn
    (y := 0) (by simpa only [sub_zero,ContinuousMap.coe_mk] using deg)
  exact ⟨z,zero _ hz⟩

/-- Linking ⇒ crossing for a disk whose trace is a weakly monotone once-around
reparametrization of a loop linked with `Z`. -/
theorem loop_linking_traced_disk_meets {U : TopologicalSpace.Opens 𝔼} {γ : freeLoop U}
    {u : C(closedDisk,U)} (trace : DiskWeakJordanTrace γ u) {Z : Set 𝔼}
    (linked : LoopLinkingLinked (fun θ => (γ θ : 𝔼)) Z) : ∃ z : closedDisk,(u z : 𝔼)∈Z := by
  obtain ⟨σ,mono,tr⟩ := trace
  obtain ⟨f,hf,zero,n,hn,deg⟩ := linked
  have value : ∀ θ,u (diskBoundary θ)=γ (σ θ) := fun θ =>
    congrArg (fun F : freeLoop U => F θ) tr
  have composite : ∀ m : ℤ,HasOrientationCircleDegree σ m →
      HasOrientationCircleDegree
        (fun θ => planeOrientationDirection (f (u (diskBoundary θ) : 𝔼))) (n*m) := by
    intro m hm
    have := deg.comp hm
    simpa only [Function.comp_def,value] using this
  let Q : C(closedBall (0:ℂ) 1,𝔼) :=
    ⟨fun z => (u z : 𝔼),continuous_subtype_val.comp u.continuous⟩
  rcases tube_weaklyMonotone_degree mono with h|h
  · exact loop_linked_meets_disk Q diskBoundary ⟨f,hf,zero,n*1,by simpa using hn,composite 1 h⟩
  · exact loop_linked_meets_disk Q diskBoundary ⟨f,hf,zero,n*(-1),by simpa using hn,composite (-1) h⟩

/-- Linking ⇒ crossing for Morrey disks. -/
theorem loop_linking_morrey_disk_meets {U : TopologicalSpace.Opens 𝔼}
    {g : SmoothRiemannianMetric 𝓘(ℝ,𝔼) U} {γ : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk g γ q) {Z : Set 𝔼} (linked : LoopLinkingLinked (fun θ => (γ θ : 𝔼)) Z) :
    ∃ z : closedDisk,(q z : 𝔼)∈Z :=
  loop_linking_traced_disk_meets hq.trace linked

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_linked_of_projection
#print axioms TwoAxisHelicoid.loop_linked_meets_disk
#print axioms TwoAxisHelicoid.loop_linking_traced_disk_meets
#print axioms TwoAxisHelicoid.loop_linking_morrey_disk_meets
