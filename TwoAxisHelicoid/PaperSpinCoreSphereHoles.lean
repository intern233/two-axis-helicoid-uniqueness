import TwoAxisHelicoid.PaperSpinSphereCircularHoleLoci
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

def spinCoreHoleDisk (g:ℕ):Option (Fin g)→SpinParamDisk SpinRiemannSphere
  | none=>SpinRiemannSphere.exteriorDisk (spinStandardOuterCenter g) ((g:ℝ)+1/8)⁻¹ (by positivity)
  | some j=>SpinRiemannSphere.affineDisk (spinBranchPairCenter j) (7/8) (by norm_num)

def spinCoreHoleRadius (g:ℕ):Option (Fin g)→ℝ
  | none=>(spinStandardOuterRadius g)⁻¹
  | some _=>3/4

theorem spinCoreHoleRoom (g:ℕ) (i:Option (Fin g)):0<spinCoreHoleRadius g i ∧
    spinCoreHoleRadius g i<(spinCoreHoleDisk g i).radius:=by
  cases i with
  | none=>
    change 0<((g:ℝ)+1/4)⁻¹ ∧ ((g:ℝ)+1/4)⁻¹<((g:ℝ)+1/8)⁻¹
    exact ⟨by positivity,inv_strictAnti₀ (by positivity) (by linarith)⟩
  | some j=>norm_num [spinCoreHoleRadius,spinCoreHoleDisk,SpinRiemannSphere.affineDisk,SpinParamDisk.ofHolomorphic]

theorem spinCoreHoleDisjoint (g:ℕ) {i k:Option (Fin g)} (ne:i≠k):
    Disjoint ((spinCoreHoleDisk g i).disk (spinCoreHoleDisk g i).radius)
      ((spinCoreHoleDisk g k).disk (spinCoreHoleDisk g k).radius):=by
  let D:=spinCoreHoleDisk g
  have two {j k:Fin g} (h:j≠k):Disjoint ((D (some j)).disk (D (some j)).radius) ((D (some k)).disk (D (some k)).radius):=by
    rw [show (D (some j)).disk (D (some j)).radius=SpinRiemannSphere.finite '' closedBall (spinBranchPairCenter j) (7/8) from SpinRiemannSphere.affineDisk_closed _ _ _,
      show (D (some k)).disk (D (some k)).radius=SpinRiemannSphere.finite '' closedBall (spinBranchPairCenter k) (7/8) from SpinRiemannSphere.affineDisk_closed _ _ _]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,eu⟩
    have eq:u=z:=OnePoint.coe_injective eu
    subst u
    have sep:=spinStandardPairSeparation (fun a=>h (Fin.ext a))
    have d:dist (spinBranchPairCenter j) z≤7/8:=by rw [dist_comm];exact hz
    have e:dist z (spinBranchPairCenter k)≤7/8:=hu
    linarith [dist_triangle (spinBranchPairCenter j) z (spinBranchPairCenter k)]
  have endp (j:Fin g):Disjoint ((D (some j)).disk (D (some j)).radius) ((D none).disk (D none).radius):=by
    rw [show (D (some j)).disk (D (some j)).radius=SpinRiemannSphere.finite '' closedBall (spinBranchPairCenter j) (7/8) from SpinRiemannSphere.affineDisk_closed _ _ _]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ he
    have outer:(g:ℝ)+1/8≤dist z (spinStandardOuterCenter g):=(SpinRiemannSphere.exteriorDisk_closed_finite _ _ _ (by positivity : 0<(g:ℝ)+1/8)).mp he
    have eq:spinBranchPairCenter j-spinStandardOuterCenter g=((2*(j:ℝ)+1-g:ℝ):ℂ):=by
      dsimp [spinBranchPairCenter,spinStandardOuterCenter];push_cast;ring
    have center:dist (spinBranchPairCenter j) (spinStandardOuterCenter g)≤(g:ℝ)-1:=by
      rw [dist_eq_norm,eq,Complex.norm_real,Real.norm_eq_abs,abs_le]
      have jg:(j:ℝ)+1≤g:=by exact_mod_cast j.isLt
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j.val]
    have dr:dist z (spinBranchPairCenter j)≤7/8:=hz
    linarith [dist_triangle z (spinBranchPairCenter j) (spinStandardOuterCenter g)]
  cases i with
  | none=>
    cases k with
    | none=>exact False.elim (ne rfl)
    | some k=>exact (endp k).symm
  | some i=>
    cases k with
    | none=>exact endp i
    | some k=>exact two (fun e=>ne (congrArg some e))

def spinCoreSphereHoles (g:ℕ):Set SpinRiemannSphere:=⋃i,spinDiskInterior (spinCoreHoleDisk g i) (spinCoreHoleRadius g i)

theorem spinCoreSphere_complement (g:ℕ) (p:SpinRiemannSphere):p∉spinCoreSphereHoles g ↔
    ∃x:ℂ,p=SpinRiemannSphere.finite x ∧ x∈spinStandardCore g:=by
  let C:=spinStandardOuterCenter g
  let R:=spinStandardOuterRadius g
  have rp:0<R:=by dsimp [R,spinStandardOuterRadius];positivity
  have outer (x:ℂ):SpinRiemannSphere.finite x∈spinDiskInterior (spinCoreHoleDisk g none) (spinCoreHoleRadius g none) ↔ R<dist x C:=
    SpinRiemannSphere.exteriorDisk_open_finite C x _ rp
  have some' (i:Fin g) (x:ℂ):SpinRiemannSphere.finite x∈spinDiskInterior (spinCoreHoleDisk g (some i)) (spinCoreHoleRadius g (some i)) ↔ x∈ball (spinBranchPairCenter i) (3/4):=by
    change SpinRiemannSphere.finite x∈spinDiskInterior (SpinRiemannSphere.affineDisk _ _ _) (3/4) ↔ _
    rw [SpinRiemannSphere.affineDisk_open]
    exact OnePoint.coe_injective.mem_set_image
  cases p using OnePoint.rec with
  | infty=>
    have inn:SpinRiemannSphere.infinity∈spinCoreSphereHoles g:=mem_iUnion.mpr ⟨none,SpinRiemannSphere.exteriorDisk_contains_infinity C _ (inv_pos.mpr rp)⟩
    constructor
    · exact fun h=>False.elim (h inn)
    · rintro ⟨x,e,_⟩;exact False.elim (OnePoint.infty_ne_coe x e)
  | coe x=>
    constructor
    · intro out
      refine ⟨x,rfl,le_of_not_gt (fun far=>out (mem_iUnion.mpr ⟨none,(outer x).mpr far⟩)),?_⟩
      rintro h
      obtain ⟨j,hj⟩:=mem_iUnion.mp h
      obtain ⟨b,ball⟩:=mem_iUnion.mp hj
      exact out (mem_iUnion.mpr ⟨some ⟨j,Finset.mem_range.mp b⟩,(some' _ x).mpr ball⟩)
    · rintro ⟨u,eq,closed,far⟩ h
      have ux:x=u:=OnePoint.coe_injective eq
      subst u
      obtain ⟨i,hi⟩:=mem_iUnion.mp h
      cases i with
      | none=>exact (not_lt_of_ge closed) ((outer x).mp hi)
      | some i=>exact far (mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨Finset.mem_range.mpr i.isLt,(some' i x).mp hi⟩⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCoreHoleDisjoint
#print axioms TwoAxisHelicoid.Paper.spinCoreSphere_complement
