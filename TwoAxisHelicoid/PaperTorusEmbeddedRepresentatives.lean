import TwoAxisHelicoid.PaperTorusCurveQuadratic
import TwoAxisHelicoid.PaperTorusAxisCircles

/-! Every nonzero class in genuine singular H₁(T;F₂) has an actual
regular smooth embedded closed straight representative. The three periods
are the two marked generators and their sum, as in the manuscript. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
variable (L : PeriodPair)

theorem torusStraightCircle_kernel (ν : L.lattice) (i : Fin 2)
    (hi : L.basis.repr ν.1 i=1) :
    (paperRealLineTorusHom L ν.1).ker=AddSubgroup.zmultiples (1:ℝ) := by
  ext t
  change periodTorusProjection L (ν.1*(t:ℂ))=0 ↔ _
  rw [periodTorusProjection_eq_zero,AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro ht
    have hm : t • ν.1∈L.lattice := by simpa only [Complex.real_smul,mul_comm] using ht
    obtain ⟨n,hn⟩ := periodPair_lattice_coordinate L hm i
    rw [map_smul,Finsupp.smul_apply,hi,smul_eq_mul,mul_one] at hn
    exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn.symm⟩
  · rintro ⟨n,hn⟩
    have ht : t=(n:ℝ) := by simpa only [zsmul_eq_mul,mul_one] using hn.symm
    subst t
    simpa [zsmul_eq_mul,mul_comm] using L.lattice.smul_mem n ν.2

theorem torusStraightCircle_embedding (ν : L.lattice) (i : Fin 2)
    (hi : L.basis.repr ν.1 i=1) :
    ∃ u : OrientationCircle → PeriodTorus L,IsClosedEmbedding u ∧
      ∀ t : ℝ,periodTorusProjection L (t • ν.1)=u (t:OrientationCircle) := by
  let hk := torusStraightCircle_kernel L ν i hi
  exact ⟨paperTorusCircle L ν.1 1 hk,
    paperTorusCircle_isClosedEmbedding L ν.1 (by norm_num) hk,
    fun t => by simp only [paperTorusCircle_coe,Complex.real_smul,mul_comm]⟩

def torusRepresentativePeriod (i : Fin 3) : L.lattice :=
  if i=0 then periodGeneratorPeriod L 0 else
    if i=1 then periodGeneratorPeriod L 1 else periodGeneratorPeriod L 0+periodGeneratorPeriod L 1

theorem torusRepresentativePeriod_unit_coordinate (i : Fin 3) :
    ∃ j : Fin 2,L.basis.repr (torusRepresentativePeriod L i).1 j=1 := by
  fin_cases i
  · refine ⟨0,?_⟩
    change L.basis.repr (periodGeneratorPeriod L 0).1 0=1
    rw [periodGeneratorPeriod_val]
    simp only [Module.Basis.repr_self_apply,ite_true]
  · refine ⟨1,?_⟩
    change L.basis.repr (periodGeneratorPeriod L 1).1 1=1
    rw [periodGeneratorPeriod_val]
    simp only [Module.Basis.repr_self_apply,ite_true]
  · refine ⟨0,?_⟩
    change L.basis.repr ((periodGeneratorPeriod L 0).1+(periodGeneratorPeriod L 1).1) 0=1
    rw [periodGeneratorPeriod_val,periodGeneratorPeriod_val]
    simp only [map_add,Finsupp.add_apply,Module.Basis.repr_self_apply,Fin.reduceEq,
      ite_true,ite_false,add_zero]

theorem torusStraightLoop_sum_homology (ν η : L.lattice) :
    torusLoopHomologyClass L (torusStraightLoop L (ν+η))=
      torusLoopHomologyClass L (torusStraightLoop L ν)+
        torusLoopHomologyClass L (torusStraightLoop L η) := by
  apply (torusSingularH1Equiv L).injective
  apply Prod.ext
  all_goals
    change singularHomologyCharacter L _ (torusLoopHomologyClass L (torusStraightLoop L (ν+η)))=
      singularHomologyCharacter L _ (_+_)
    rw [torusStraightLoop_character]
    rw [(singularHomologyCharacter L _).hom.map_add]
    change _=singularHomologyCharacter L _ (torusLoopHomologyClass L (torusStraightLoop L ν))+
      singularHomologyCharacter L _ (torusLoopHomologyClass L (torusStraightLoop L η))
    rw [torusStraightLoop_character,torusStraightLoop_character,map_add]

theorem torusRepresentativePeriod_homology (i : Fin 3) :
    torusSingularH1Equiv L (torusLoopHomologyClass L (torusStraightLoop L (torusRepresentativePeriod L i)))=
      if i=0 then (1,0) else if i=1 then (0,1) else (1,1) := by
  have h0 : torusSingularH1Equiv L (torusH1Generator L 0)=(1,0) :=
    by change torusH1Coordinates L _=_; simpa using torusH1Coordinates_generators L 0
  have h1 : torusSingularH1Equiv L (torusH1Generator L 1)=(0,1) :=
    by change torusH1Coordinates L _=_; simpa using torusH1Coordinates_generators L 1
  change torusSingularH1Equiv L (torusLoopHomologyClass L (torusStraightLoop L (torusRepresentativePeriod L i)))=_
  unfold torusH1Generator at h0 h1
  fin_cases i <;>
    simp [torusRepresentativePeriod,torusStraightLoop_sum_homology,h0,h1]

/-- The three literal straight circles exhaust the nonzero singular-H₁
classes, with no assumed representative or substituted coordinate type. -/
theorem torus_nonzero_homology_has_embedded_representative
    (a : torusSingularH1 L) (ha : a≠0) :
    ∃ i : Fin 3,
      torusLoopHomologyClass L (torusStraightLoop L (torusRepresentativePeriod L i))=a ∧
      ∃ u : OrientationCircle → PeriodTorus L,IsClosedEmbedding u ∧
        (∀ t : ℝ,periodTorusProjection L (t • (torusRepresentativePeriod L i).1)=u (t:OrientationCircle)) ∧
        ContDiff ℝ ∞ (fun t : ℝ => t • (torusRepresentativePeriod L i).1) ∧
        ∀ t : ℝ,deriv (fun s : ℝ => s • (torusRepresentativePeriod L i).1) t≠0 := by
  have he : ∃ i : Fin 3,torusLoopHomologyClass L
      (torusStraightLoop L (torusRepresentativePeriod L i))=a := by
    have hz : torusSingularH1Equiv L a≠0 := fun h => ha ((torusSingularH1Equiv L).map_eq_zero_iff.mp h)
    generalize hxy : torusSingularH1Equiv L a=v at hz
    rcases v with ⟨x,y⟩
    rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl
    · exact False.elim (hz rfl)
    · refine ⟨1,(torusSingularH1Equiv L).injective ?_⟩
      simp [torusRepresentativePeriod_homology,hxy]
    · refine ⟨0,(torusSingularH1Equiv L).injective ?_⟩
      simp [torusRepresentativePeriod_homology,hxy]
    · refine ⟨2,(torusSingularH1Equiv L).injective ?_⟩
      simp [torusRepresentativePeriod_homology,hxy]
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := torusRepresentativePeriod_unit_coordinate L i
  obtain ⟨u,hu,hup⟩ := torusStraightCircle_embedding L _ j hj
  refine ⟨i,hi,u,hu,hup,contDiff_id.smul contDiff_const,?_⟩
  have hn : (torusRepresentativePeriod L i).1≠0 := by
    intro h
    rw [h,map_zero,Finsupp.zero_apply] at hj
    exact zero_ne_one hj
  intro t
  have hd : HasDerivAt (fun s : ℝ => s • (torusRepresentativePeriod L i).1)
      (torusRepresentativePeriod L i).1 t := by
    simpa using (hasDerivAt_id t).smul_const (torusRepresentativePeriod L i).1
  rw [hd.deriv]
  exact hn

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusStraightCircle_embedding
#print axioms TwoAxisHelicoid.Paper.torus_nonzero_homology_has_embedded_representative
