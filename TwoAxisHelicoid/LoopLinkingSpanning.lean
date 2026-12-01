import TwoAxisHelicoid.LoopLinkingCore
import TwoAxisHelicoid.LoopLinkingMeridian
import TwoAxisHelicoid.Vendor.Plateau.Topology.ClosedBall.Retraction
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
Checking the linking hypothesis: odd transverse crossings with a spanning disk.

This is the verifiable form of "linked" used in the CM applications. Let `S`
be a differentiable map of the plane whose restriction to the closed unit disk
spans the loop `θ ↦ S (e^{2πiθ})` (in the F6 application: the push-off
`φ + 3ℓ n` of a smooth disk on `Σ`). Close the segment `[y₁, y₂]` by any curve
`μ` from `y₂` to `y₁` that misses `S` (in the application: a curve on `Σ`).

* `loop_linking_spanning_disk_degree`: for a closed polygon whose closing edge
  `S` crosses transversally at the finite set `C` of interior points, and
  which `S` misses elsewhere on the closed disk, the solid-angle field winds
  along the boundary loop by `Σ_{z∈C} ±1` (sum of the meridian windings of
  LoopLinkingMeridian, via `winding_sum_of_finite_plane_singularities` on the
  closed-disk retraction).
* `loop_linking_spanning_disk_linked`: if `S` crosses `[y₁, y₂]` transversally
  an odd number of times, the boundary loop is linked, in the sense of
  `LoopLinkingLinked`, with `[y₁, y₂] ∪ thickening ε (range μ)` for every
  `ε > 0` (replace `μ` by an inscribed polygon of mesh `< ε`, uniform
  continuity; parity of a sum of `±1`).
* `loop_linking_traced_disk_meets_segment`: hence every disk whose trace is a
  weakly monotone once-around reparametrization of that loop and which misses
  `μ` meets the segment itself (compactness gives the `ε`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Topology Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold Topology

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The degree of the polygon field along the boundary loop of a spanning
disk is a sum of `±1` over the transverse crossings with the closing edge. -/
theorem loop_linking_spanning_disk_degree {p : ℕ → 𝔼} {k : ℕ} (close : p (k+1)=p 0)
    (hd : p k≠p (k+1)) {S : ℂ → 𝔼} (hS : Differentiable ℝ S) (C : Finset ℂ)
    (Cin : ∀ z∈C,‖z‖<1)
    (off : ∀ z∈closedBall (0:ℂ) 1,z∉C → ∀ j≤k,S z∉segment ℝ (p j) (p (j+1)))
    (onEdge : ∀ z∈C,S z∈openSegment ℝ (p k) (p (k+1)))
    (offOther : ∀ z∈C,∀ i<k,S z∉segment ℝ (p i) (p (i+1)))
    (transverse : ∀ z∈C,∀ ζ : ℂ,∀ t : ℝ,fderiv ℝ S z ζ=t • (p (k+1)-p k) → ζ=0) :
    ∃ n : ℂ → ℤ,(∀ z∈C,n z=1 ∨ n z= -1) ∧
      HasOrientationCircleDegree
        (fun a => planeOrientationDirection (loopLinkingField p (k+1) (S (orientationRay a))))
        (∑ z∈C,n z) := by
  let ρ := ClosedBall.retraction (0:ℂ) zero_le_one
  let F := fun z : ℂ => planeOrientationDirection (loopLinkingField p (k+1) (S (ρ z)))
  have ρC : ∀ z,z∉C → (ρ z : ℂ)∉C := by
    intro z hz hmem
    by_cases hb : z∈closedBall (0:ℂ) 1
    · rw [ClosedBall.retraction_apply_of_mem _ _ hb] at hmem
      exact hz hmem
    · have hs := ClosedBall.retraction_mem_sphere_of_not_mem (0:ℂ) zero_le_one hb
      have hlt := Cin _ hmem
      rw [mem_sphere,dist_zero_right] at hs
      linarith
  have nz : ∀ z,z∉C → loopLinkingField p (k+1) (S (ρ z))≠0 := by
    intro z hz h0
    obtain ⟨j,hj,hmem⟩ := loop_linking_field_eq_zero close h0
    exact off _ (ρ z).2 (ρC z hz) j (Nat.lt_succ_iff.mp hj) hmem
  have hc : Continuous fun w : ℂ => loopLinkingField p (k+1) (S (ρ w)) :=
    (loop_linking_field_continuous p (k+1)).comp
      (hS.continuous.comp (continuous_subtype_val.comp ρ.continuous))
  have cont : ContinuousOn F (C : Set ℂ)ᶜ := fun z hz =>
    ((planeOrientationDirection_continuousAt (nz z hz)).comp
      (f := fun w : ℂ => loopLinkingField p (k+1) (S (ρ w))) hc.continuousAt).continuousWithinAt
  have loc : ∀ z∈C,∃ n : ℤ,(n=1 ∨ n= -1) ∧ HasLocalWinding F z n := by
    intro z hz
    obtain ⟨n,hn,w⟩ := loop_linking_field_transverse_winding close hd hS.continuous
      (hS z).hasFDerivAt (onEdge z hz) (offOther z hz) (transverse z hz)
    refine ⟨n,hn,w.congr ?_⟩
    have hball : z∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (Cin z hz)
    filter_upwards [ClosedBall.retraction_eventuallyEq_id (0:ℂ) zero_le_one hball] with w hw
    change planeOrientationDirection (loopLinkingField p (k+1) (S (ρ w)))=
      planeOrientationDirection (loopLinkingField p (k+1) (S w))
    rw [hw]
    rfl
  choose! n hn hloc using loc
  refine ⟨n,hn,?_⟩
  have sum := winding_sum_of_finite_plane_singularities C F n cont hloc one_pos Cin
  have e : (fun a => F ((1:ℝ) • orientationRay a))=
      fun a => planeOrientationDirection (loopLinkingField p (k+1) (S (orientationRay a))) := by
    funext a
    have ha : orientationRay a∈closedBall (0:ℂ) 1 := by
      simp [mem_closedBall,dist_zero_right]
    change planeOrientationDirection (loopLinkingField p (k+1) (S (ρ ((1:ℝ) • orientationRay a))))=_
    rw [one_smul,ClosedBall.retraction_apply_of_mem _ _ ha]
  rw [e] at sum
  exact sum

/-- A sum of `±1` over a finite set of odd cardinality is nonzero. -/
theorem loop_linking_odd_sum_ne_zero (C : Finset ℂ) (n : ℂ → ℤ) (hn : ∀ z∈C,n z=1 ∨ n z= -1)
    (odd : Odd C.card) : ∑ z∈C,n z≠0 := by
  classical
  have parity : ∀ s : Finset ℂ,(∀ z∈s,n z=1 ∨ n z= -1) → ∃ m : ℤ,∑ z∈s,n z=s.card+2*m := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0,by simp⟩
    | @insert a s ha ih =>
      intro hs
      obtain ⟨m,hm⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
      rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,hm]
      rcases hs a (Finset.mem_insert_self a s) with h|h
      · exact ⟨m,by rw [h]; push_cast; ring⟩
      · exact ⟨m-1,by rw [h]; push_cast; ring⟩
  obtain ⟨m,hm⟩ := parity C hn
  obtain ⟨r,hr⟩ := odd
  intro h0
  rw [h0,hr] at hm
  push_cast at hm
  omega

/-- **Verification of the linking hypothesis.** A spanning disk crossing the
segment `[y₁, y₂]` transversally an odd number of times links its boundary
loop with the segment closed up by any curve `μ` that misses the disk; since
`μ` need not be polygonal, the statement is for every `ε`-neighborhood of
`μ`. -/
theorem loop_linking_spanning_disk_linked {S : ℂ → 𝔼} (hS : Differentiable ℝ S) {y₁ y₂ : 𝔼}
    (μ : Path y₂ y₁) (away : ∀ t,∀ z∈closedBall (0:ℂ) 1,S z≠μ t)
    (C : Finset ℂ) (Cin : ∀ z∈C,‖z‖<1) (odd : Odd C.card)
    (cross : ∀ z∈closedBall (0:ℂ) 1,S z∈segment ℝ y₁ y₂ ↔ z∈C)
    (transverse : ∀ z∈C,∀ ζ : ℂ,∀ t : ℝ,fderiv ℝ S z ζ=t • (y₂-y₁) → ζ=0)
    {ε : ℝ} (hε : 0<ε) :
    LoopLinkingLinked (fun θ => S (orientationRay θ)) (segment ℝ y₁ y₂ ∪ thickening ε (range μ)) := by
  classical
  -- the closing curve stays a definite distance away from the disk
  have Kc : IsCompact (range μ) := isCompact_range μ.continuous
  have Wc : IsCompact (S '' closedBall (0:ℂ) 1) := (isCompact_closedBall 0 1).image hS.continuous
  have disj : Disjoint (range μ) (S '' closedBall (0:ℂ) 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t,rfl⟩ ⟨z,hz,e⟩
    exact away t z hz e
  obtain ⟨δ,hδ,hsep⟩ := disj.exists_thickenings Kc Wc.isClosed
  set ε' := min ε δ with hε'def
  have hε' : 0<ε' := lt_min hε hδ
  have Sfar : ∀ z∈closedBall (0:ℂ) 1,S z∉thickening ε' (range μ) := by
    intro z hz hmem
    have h1 : S z∈thickening δ (range μ) := thickening_mono (min_le_right _ _) _ hmem
    have h2 : S z∈thickening δ (S '' closedBall (0:ℂ) 1) :=
      self_subset_thickening hδ _ ⟨z,hz,rfl⟩
    exact Set.disjoint_left.mp hsep h1 h2
  -- an inscribed polygon of small mesh
  obtain ⟨η,hη,hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous μ.continuous) ε' hε'
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hη
  set M := N+1 with hMdef
  have hMpos : (0:ℝ)<M := by rw [hMdef]; positivity
  let t : ℕ → unitInterval := fun j => Set.projIcc (0:ℝ) 1 zero_le_one (j/M)
  let p : ℕ → 𝔼 := fun j => if j≤M then μ (t j) else y₂
  have hp : ∀ j≤M,p j=μ (t j) := fun j hj => by simp [p,hj]
  have p0 : p 0=y₂ := by
    rw [hp 0 (Nat.zero_le _)]
    have : t 0=0 := by simp [t]
    rw [this,μ.source]
  have pM : p M=y₁ := by
    rw [hp M le_rfl]
    have : t M=1 := by
      simp only [t]
      rw [div_self hMpos.ne',Set.projIcc_right]
      rfl
    rw [this,μ.target]
  have pM1 : p (M+1)=y₂ := by simp [p]
  have close : p (M+1)=p 0 := pM1.trans p0.symm
  -- the short edges lie in the `ε'`-neighborhood of the curve
  have edges : ∀ j<M,segment ℝ (p j) (p (j+1))⊆thickening ε' (range μ) := by
    intro j hj x hx
    rw [hp j hj.le,hp (j+1) hj] at hx
    have hd : dist (t (j+1)) (t j)<η := by
      have hl := (LipschitzWith.projIcc (zero_le_one : (0:ℝ)≤1)).dist_le_mul
        (((j+1:ℕ):ℝ)/M) ((j:ℝ)/M)
      have e : dist (((j+1:ℕ):ℝ)/M) ((j:ℝ)/M)=1/M := by
        rw [Real.dist_eq,show (((j+1:ℕ):ℝ)/M)-(j:ℝ)/M=1/M by push_cast; ring,
          abs_of_pos (by positivity)]
      have h1 : 1/(M:ℝ)<η := by rw [hMdef]; push_cast; exact hN
      simp only [NNReal.coe_one,one_mul] at hl
      exact hl.trans_lt (e ▸ h1)
    have hdμ := hunif hd
    have hseg := (convex_closedBall (μ (t j)) (dist (μ (t (j+1))) (μ (t j)))).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl) hx
    exact Metric.mem_thickening_iff.mpr ⟨μ (t j),⟨t j,rfl⟩,
      (mem_closedBall.mp hseg).trans_lt hdμ⟩
  -- the crossings are interior points of the closing edge `[y₁, y₂]`
  obtain ⟨z₀,hz₀⟩ : C.Nonempty := Finset.card_pos.mp odd.pos
  have hne : y₁≠y₂ := by
    intro e
    have h := (cross z₀ (ball_subset_closedBall (mem_ball_zero_iff.mpr (Cin z₀ hz₀)))).mpr hz₀
    rw [e,segment_same] at h
    exact away 0 z₀ (ball_subset_closedBall (mem_ball_zero_iff.mpr (Cin z₀ hz₀)))
      (by rw [μ.source]; exact h)
  have hCb : ∀ z∈C,z∈closedBall (0:ℂ) 1 := fun z hz =>
    ball_subset_closedBall (mem_ball_zero_iff.mpr (Cin z hz))
  obtain ⟨n,hn,deg⟩ := loop_linking_spanning_disk_degree (p := p) (k := M) close
    (by rw [pM,pM1]; exact hne) hS C Cin
    (fun z hz hzC j hj => by
      rcases lt_or_eq_of_le hj with hlt|rfl
      · exact fun hmem => Sfar z hz (edges j hlt hmem)
      · rw [pM,pM1]
        exact fun hmem => hzC ((cross z hz).mp hmem))
    (fun z hz => by
      rw [pM,pM1]
      refine mem_openSegment_of_ne_left_right ?_ ?_ ((cross z (hCb z hz)).mpr hz)
      · intro e
        exact away 1 z (hCb z hz) (by rw [μ.target]; exact e.symm)
      · intro e
        exact away 0 z (hCb z hz) (by rw [μ.source]; exact e.symm))
    (fun z hz i hi hmem => Sfar z (hCb z hz) (edges i hi hmem))
    (fun z hz ζ s hs => transverse z hz ζ s (by rw [pM,pM1] at hs; exact hs))
  refine ⟨loopLinkingField p (M+1),loop_linking_field_continuous p (M+1),fun x hx => ?_,
    _,loop_linking_odd_sum_ne_zero C n hn odd,deg⟩
  obtain ⟨j,hj,hmem⟩ := loop_linking_field_eq_zero close hx
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt|rfl
  · exact Or.inr (thickening_mono (min_le_left _ _) _ (edges j hlt hmem))
  · rw [pM,pM1] at hmem
    exact Or.inl hmem

/-- **CM configuration, abstract form.** A disk whose trace is a weakly
monotone once-around reparametrization of the boundary loop of `S`, and which
misses the closing curve `μ`, meets the segment `[y₁, y₂]` when `S` misses
`μ` and crosses the segment transversally an odd number of times. -/
theorem loop_linking_traced_disk_meets_segment {U : TopologicalSpace.Opens 𝔼} {γ : freeLoop U}
    {u : C(closedDisk,U)} (trace : DiskWeakJordanTrace γ u) {S : ℂ → 𝔼} (hS : Differentiable ℝ S)
    (boundary : ∀ θ,(γ θ : 𝔼)=S (orientationRay θ)) {y₁ y₂ : 𝔼} (μ : Path y₂ y₁)
    (uμ : ∀ z t,(u z : 𝔼)≠μ t) (Sμ : ∀ t,∀ z∈closedBall (0:ℂ) 1,S z≠μ t)
    (C : Finset ℂ) (Cin : ∀ z∈C,‖z‖<1) (odd : Odd C.card)
    (cross : ∀ z∈closedBall (0:ℂ) 1,S z∈segment ℝ y₁ y₂ ↔ z∈C)
    (transverse : ∀ z∈C,∀ ζ : ℂ,∀ t : ℝ,fderiv ℝ S z ζ=t • (y₂-y₁) → ζ=0) :
    ∃ z : closedDisk,(u z : 𝔼)∈segment ℝ y₁ y₂ := by
  have Kc : IsCompact (range μ) := isCompact_range μ.continuous
  have Uc : IsCompact (range fun z : closedDisk => (u z : 𝔼)) :=
    isCompact_range (continuous_subtype_val.comp u.continuous)
  have disj : Disjoint (range μ) (range fun z : closedDisk => (u z : 𝔼)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t,rfl⟩ ⟨z,e⟩
    exact uμ z t e
  obtain ⟨δ,hδ,hsep⟩ := disj.exists_thickenings Kc Uc.isClosed
  have linked := loop_linking_spanning_disk_linked hS μ Sμ C Cin odd cross transverse hδ
  have e : (fun θ => (γ θ : 𝔼))=fun θ => S (orientationRay θ) := funext boundary
  obtain ⟨z,hz⟩ := loop_linking_traced_disk_meets trace (e ▸ linked)
  rcases hz with h|h
  · exact ⟨z,h⟩
  · exact ((Set.disjoint_left.mp hsep h) (self_subset_thickening hδ _ ⟨z,rfl⟩)).elim

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_spanning_disk_degree
#print axioms TwoAxisHelicoid.loop_linking_spanning_disk_linked
#print axioms TwoAxisHelicoid.loop_linking_traced_disk_meets_segment
