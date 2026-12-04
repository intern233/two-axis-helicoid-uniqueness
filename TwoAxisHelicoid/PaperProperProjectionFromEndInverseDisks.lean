import TwoAxisHelicoid.PaperFinitePhysicalRayContinuation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- A properly immersed connected surface with uniformly controlled projection
inverses outside its core satisfies a linear spatial coercivity estimate.
No local finiteness of fibers or properness of the projection is an input. -/
theorem physical_projection_is_coercive_from_end_inverse_disks
    {M E F:Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [ProperSpace F]
    (G:M→E) (X:M→F) (cg:Continuous G) (proper:IsProperMap X)
    {U:Set M} (op:IsOpen U) {core:M} (missing:core∉U)
    (loc:IsLocalHomeomorph (fun p:U=>G p)) {R C:ℝ} (rp:0≤R) (cp:0≤C)
    (compactCore:∀q∉U,‖X q‖≤R ∧ ‖G q‖≤R)
    (localDisks:∀q∈U,∃r>0,∃D:PhysicalProjectionInverseDisk G X U C q r,∀ᶠ y in 𝓝 q,D.sectionMap (G y)=y):
    ∀p:M,‖X p‖≤R+C*(R+‖G p‖):=by
  intro p
  by_contra! far
  have pu:p∈U:=by
    by_contra bad
    have bound:0≤C*(R+‖G p‖):=mul_nonneg cp (add_nonneg rp (norm_nonneg _))
    linarith only [far,bound,(compactCore p bad).1]
  apply full_projection_ray_lifts_cannot_avoid_core G cg op missing loc (⟨p,pu⟩:U)
  intro z
  let v:=z-G p
  let K:={q:M|dist (G q) (G p)≤‖v‖ ∧ dist (X q) (X p)≤C*dist (G q) (G p)}
  have kclosed:IsClosed K:=(isClosed_le (cg.dist continuous_const) continuous_const).inter
    (isClosed_le (proper.continuous.dist continuous_const) (continuous_const.mul (cg.dist continuous_const)))
  have kc:IsCompact K:=(proper.isCompact_preimage (isCompact_closedBall (X p) (C*‖v‖))).of_isClosed_subset kclosed
    (fun _ h=>show _≤_ from h.2.trans (mul_le_mul_of_nonneg_left h.1 cp))
  have included:K⊆U:=by
    intro q h
    by_contra miss
    have core:=compactCore q miss
    have gp:dist (G q) (G p)≤R+‖G p‖:=by rw [dist_eq_norm];exact (norm_sub_le _ _).trans (by linarith only [core.2])
    have xp:‖X p‖≤‖X q‖+dist (X q) (X p):=by have h:=dist_triangle (X p) (X q) 0;simpa only [dist_zero_right,dist_comm (X p) (X q),add_comm] using h
    exact far.not_ge (xp.trans (add_le_add core.1 (h.2.trans (mul_le_mul_of_nonneg_left gp cp))))
  obtain ⟨r,pos,steps⟩:=compact_uniform_physical_projection_inverse_disks cg kc (fun q h=>localDisks q (included h))
  have guard(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(q:M)(eq:G q=G p+t • v)(sp:dist (X q) (X p)≤C*(t*‖v‖)):q∈K:=by
    have d:dist (G q) (G p)=t*‖v‖:=by rw [eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact ⟨d ▸ (show t*‖v‖≤‖v‖ by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg v)]),d.symm ▸ sp⟩
  obtain ⟨f,cf,base,ray⟩:=physical_ray_lift_from_uniform_guarded_inverse_disks G X U K p pu v pos guard steps
  exact ⟨f,cf,Subtype.ext base,ray⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_projection_is_coercive_from_end_inverse_disks
