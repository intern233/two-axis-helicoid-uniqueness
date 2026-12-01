import TwoAxisHelicoid.PaperTorusHomologyQuadratic
import TwoAxisHelicoid.TorusGeneratorIntersections
import TwoAxisHelicoid.PaperSpinHomologyTurning
import TwoAxisHelicoid.SpinGeneratorHolonomy

/-! Actual transverse representatives of the genuine singular-H₁ basis.
Their intersection is counted as a set of points of the actual quotient torus.
The diagonal entries use disjoint translated representatives of the same class.
These geometric computations are separate from a theorem of invariance under
arbitrary transverse representatives, which is not assumed here. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1200000
variable (L : PeriodPair)

/-- A closed geometric basis loop based at any actual torus point. -/
def torusGeometricBasisLoop (z : ℂ) (i : Fin 2) :
    Path (periodTorusProjection L z) (periodTorusProjection L z) where
  toFun s := periodTorusProjection L (z+s.1 • L.basis i)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp
    (continuous_const.add (continuous_subtype_val.smul continuous_const))
  source' := by simp
  target' := by
    simpa [periodGeneratorPeriod_val] using periodTorusProjection_add_lattice L z (periodGeneratorPeriod L i).1
      (periodGeneratorPeriod L i).2

theorem torusGeometricBasisLoop_homology (z : ℂ) (i : Fin 2) :
    torusLoopHomologyClass L (torusGeometricBasisLoop L z i)=torusH1Generator L i := by
  apply (torusSingularH1Equiv L).injective
  apply Prod.ext
  all_goals
    change singularHomologyCharacter L _ (torusLoopHomologyClass L (torusGeometricBasisLoop L z i))=
      singularHomologyCharacter L _ (torusH1Generator L i)
    rw [torusH1Generator_character]
    let f : C(unitInterval,ℂ) := ⟨fun s => z+s.1 • L.basis i,
      continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
    apply torusLoopHomologyClass_character_lift L _ z _ f rfl
    · simp [f]
    · simp [f,periodGeneratorPeriod_val]

def torusGeometricBasisCurve (z : ℂ) (i : Fin 2) : Set (PeriodTorus L) :=
  (fun s : ℝ => periodTorusProjection L (z+s • L.basis i)) '' Ico 0 1

private theorem torusGeometricBasis_equal_coordinate {z : ℂ} {s r : ℝ} (i k j : Fin 2)
    (he : periodTorusProjection L (z+s • L.basis i)=periodTorusProjection L (z+r • L.basis k)) :
    ∃ n : ℤ,(if i=j then s else 0)-(if k=j then r else 0)=(n:ℝ) := by
  have hm : (z+s • L.basis i)-(z+r • L.basis k)∈L.lattice :=
    (periodTorusProjection_eq_iff L _ _).mp he.symm
  obtain ⟨n,hn⟩ := periodPair_lattice_coordinate L hm j
  refine ⟨n,?_⟩
  simp only [map_sub,map_add,map_smul,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
    Module.Basis.repr_self_apply,smul_eq_mul] at hn
  simpa only [mul_ite,mul_one,mul_zero,add_sub_add_left_eq_sub] using hn

/-- Half-open parametrizations of the two actual basis circles are injective. -/
theorem torusGeometricBasisCurve_simple (z : ℂ) (i : Fin 2) :
    InjOn (fun s : ℝ => periodTorusProjection L (z+s • L.basis i)) (Ico 0 1) := by
  intro s hs r hr he
  have hn := torusGeometricBasis_equal_coordinate L i i i he
  simp only [ite_true] at hn
  have hzero := real_integer_between_neg_one_one
    (by linarith [hs.1,hr.2] : -1<s-r) (by linarith [hs.2,hr.1] : s-r<1) hn
  linarith

/-- The geometric intersection consists of precisely one actual torus point. -/
theorem torusGeometricBasisCurve_intersection (z : ℂ) :
    torusGeometricBasisCurve L z 0 ∩ torusGeometricBasisCurve L z 1={periodTorusProjection L z} := by
  ext q
  constructor
  · rintro ⟨⟨s,hs,he⟩,⟨r,hr,hf⟩⟩
    have h0 := torusGeometricBasis_equal_coordinate L 0 1 0 (he.trans hf.symm)
    have h1 := torusGeometricBasis_equal_coordinate L 0 1 1 (he.trans hf.symm)
    norm_num only [Fin.reduceEq,ite_true,ite_false,sub_zero,zero_sub] at h0 h1
    have hs0 := real_integer_between_neg_one_one (by linarith [hs.1] : -1<s) hs.2 h0
    subst s
    simpa using he.symm
  · rintro rfl
    constructor <;> exact ⟨0,by norm_num,by simp⟩

/-- Both velocities are computed from the actual affine lifts. -/
theorem torusGeometricBasisCurve_transverse (z : ℂ) (s : ℝ) :
    LinearIndependent ℝ (fun i : Fin 2 => deriv (fun t : ℝ => z+t • L.basis i) s) := by
  have hd (i : Fin 2) : HasDerivAt (fun t : ℝ => z+t • L.basis i) (L.basis i) s := by
    simpa using ((hasDerivAt_id s).smul_const (L.basis i)).const_add z
  simpa only [(hd _).deriv] using L.basis.linearIndependent

/-- A translated parallel representative of each generator is disjoint
from the original and has the same actual singular-H₁ class. -/
theorem torusGeometricBasisCurve_parallel_disjoint (z : ℂ) (i : Fin 2) :
    Disjoint (torusGeometricBasisCurve L z i)
      (torusGeometricBasisCurve L (z+(1/2:ℝ) • L.basis (1-i)) i) := by
  rw [Set.disjoint_left]
  rintro q ⟨s,hs,he⟩ ⟨r,hr,hf⟩
  have hm : (z+s • L.basis i)-((z+(1/2:ℝ) • L.basis (1-i))+r • L.basis i)∈L.lattice :=
    (periodTorusProjection_eq_iff L _ _).mp (hf.trans he.symm)
  obtain ⟨n,hn⟩ := periodPair_lattice_coordinate L hm (1-i)
  have hij : i≠1-i := by fin_cases i <;> decide
  have hval : (-1/2:ℝ)=(n:ℝ) := by
    simp only [map_sub,map_add,map_smul,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
      Module.Basis.repr_self_apply,smul_eq_mul,hij,ite_false,ite_true,mul_zero,mul_one,
      add_zero] at hn
    linarith
  have hz : (2:ℝ)*n= -1 := by linarith
  have hi : (2:ℤ)*n= -1 := by exact_mod_cast hz
  omega

/-- The coordinate pairing equals the mod-two number of actual transverse
intersection points on the two geometric generators. -/
theorem torusHomologyIntersection_basis_geometric (z : ℂ) :
    torusHomologyIntersectionCoordinates L
      (torusLoopHomologyClass L (torusGeometricBasisLoop L z 0))
      (torusLoopHomologyClass L (torusGeometricBasisLoop L z 1))=
        ((torusGeometricBasisCurve L z 0 ∩ torusGeometricBasisCurve L z 1).ncard : ZMod 2) := by
  rw [torusGeometricBasisLoop_homology,torusGeometricBasisLoop_homology,
    torusGeometricBasisCurve_intersection,Set.ncard_singleton]
  change torusIntersectionModTwo (torusH1Coordinates L (torusH1Generator L 0))
    (torusH1Coordinates L (torusH1Generator L 1))=1
  simp [torusH1Coordinates_generators,torusIntersectionModTwo]

/-- Actual point-count matrix, using a parallel perturbation for equal
indices and the original transverse circles for different indices. -/
def torusGeometricGeneratorCount (z : ℂ) (i j : Fin 2) : ℕ :=
  (torusGeometricBasisCurve L z i ∩ torusGeometricBasisCurve L
    (if i=j then z+(1/2:ℝ) • L.basis (1-i) else z) j).ncard

theorem torusHomologyIntersection_all_generators_geometric (z : ℂ) (i j : Fin 2) :
    torusHomologyIntersectionCoordinates L (torusH1Generator L i) (torusH1Generator L j)=
      (torusGeometricGeneratorCount L z i j : ZMod 2) := by
  have hd (k : Fin 2) : torusGeometricGeneratorCount L z k k=0 := by
    unfold torusGeometricGeneratorCount
    rw [ite_eq_left rfl,(torusGeometricBasisCurve_parallel_disjoint L z k).inter_eq]
    exact Set.ncard_empty _
  have h01 : torusGeometricGeneratorCount L z 0 1=1 := by
    simp [torusGeometricGeneratorCount,torusGeometricBasisCurve_intersection]
  have h10 : torusGeometricGeneratorCount L z 1 0=1 := by
    unfold torusGeometricGeneratorCount
    norm_num only [Fin.reduceEq,ite_false]
    rw [Set.inter_comm,torusGeometricBasisCurve_intersection,Set.ncard_singleton]
  change torusIntersectionModTwo (torusH1Coordinates L (torusH1Generator L i))
    (torusH1Coordinates L (torusH1Generator L j))=_
  fin_cases i <;> fin_cases j <;>
    simp [torusH1Coordinates_generators,torusIntersectionModTwo,hd,h01,h10]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusGeometricBasisLoop_homology
#print axioms TwoAxisHelicoid.Paper.torusHomologyIntersection_basis_geometric
#print axioms TwoAxisHelicoid.Paper.torusGeometricBasisCurve_parallel_disjoint

#print axioms TwoAxisHelicoid.Paper.torusHomologyIntersection_all_generators_geometric
