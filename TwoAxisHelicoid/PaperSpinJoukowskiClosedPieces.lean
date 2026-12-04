import TwoAxisHelicoid.PaperSpinJoukowskiCapMembership
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

def spinPairSphereHoles :Set SpinRiemannSphere:=spinDiskInterior (spinFinitePairSphereDisk false) (4/3) ∪
    spinDiskInterior (spinFinitePairSphereDisk true) (4/3)

theorem spinPairSphereHoles_at_ends:
    SpinRiemannSphere.finite 0∈spinPairSphereHoles ∧ SpinRiemannSphere.infinity∈spinPairSphereHoles:=by
  have zero:SpinRiemannSphere.finite 0∈spinDiskInterior (spinFinitePairSphereDisk false) (4/3):=
    spin_small_Joukowski_cap_iff.mpr ⟨by norm_num,by norm_num [spinJoukowskiCapRead]⟩
  refine ⟨Or.inl zero,Or.inr ((spin_large_Joukowski_cap_iff _).mpr ?_)⟩
  rw [SpinRiemannSphere.inversion_infty];exact zero

theorem spinPairSphereHoles_iff {j:ℕ} {v:ℂ} (nz:v≠0):
    SpinRiemannSphere.finite v∈spinPairSphereHoles ↔ 3/4<dist (spinJoukowskiBase j v) (spinBranchPairCenter j):=by
  have invBase:spinJoukowskiBase j v⁻¹=spinJoukowskiBase j v:=by rw [spinJoukowskiBase,spinJoukowskiBase,inv_inv,add_comm v⁻¹]
  have invRead:spinJoukowskiCapRead v⁻¹=spinJoukowskiCapRead v:=by
    rw [spinJoukowskiCapRead_base j (inv_ne_zero nz),spinJoukowskiCapRead_base j nz,invBase]
  have big:SpinRiemannSphere.finite v∈spinDiskInterior (spinFinitePairSphereDisk true) (4/3) ↔
      1<‖v‖ ∧ ‖spinJoukowskiCapRead v‖<4/3:=by
    rw [spin_large_Joukowski_cap_iff,SpinRiemannSphere.finite_inversion nz,spin_small_Joukowski_cap_iff,invRead,norm_inv]
    have h:‖v‖⁻¹<1 ↔ 1<‖v‖:=by simpa using (inv_lt_comm₀ (norm_pos_iff.mpr nz) zero_lt_one : ‖v‖⁻¹<1 ↔ _)
    rw [h]
  change (_ ∨ _) ↔ _
  rw [spin_small_Joukowski_cap_iff,big]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact (spinJoukowski_far_iff nz a.ne).mpr b
    · exact (spinJoukowski_far_iff nz a.ne').mpr b
  · intro h
    have n:‖v‖≠1:=by
      intro e
      have b:=spinJoukowski_distance_at_unit j e
      linarith
    have small:‖spinJoukowskiCapRead v‖<4/3:=(spinJoukowski_far_iff nz n).mp h
    rcases lt_or_gt_of_ne n with l|r
    · exact Or.inl ⟨l,small⟩
    · exact Or.inr ⟨r,small⟩

theorem spinPairSphere_complement (j:ℕ) (p:SpinRiemannSphere):p∉spinPairSphereHoles ↔
    ∃v:ℂ, v≠0 ∧ p=SpinRiemannSphere.finite v ∧ spinJoukowskiBase j v∈spinStandardPairDisk j:=by
  cases p using OnePoint.rec with
  | infty=>
    constructor
    · intro h;exact False.elim (h spinPairSphereHoles_at_ends.2)
    · rintro ⟨v,_,eq,_⟩;exact False.elim (OnePoint.infty_ne_coe v eq)
  | coe z=>
    constructor
    · intro h
      have nz:z≠0:=by intro e;subst z;exact h spinPairSphereHoles_at_ends.1
      exact ⟨z,nz,rfl,le_of_not_gt (fun far=>h ((spinPairSphereHoles_iff nz (j:=j)).mpr far))⟩
    · rintro ⟨v,nz,eq,inside⟩
      have zv:z=v:=OnePoint.coe_injective eq
      subst v
      exact fun hit=>(not_lt_of_ge (show dist _ _≤3/4 from inside)) ((spinPairSphereHoles_iff nz).mp hit)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPairSphereHoles_at_ends
#print axioms TwoAxisHelicoid.Paper.spinPairSphere_complement
