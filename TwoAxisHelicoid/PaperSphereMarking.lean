import TwoAxisHelicoid.PaperGaussMarkingContinuity

/-! A single sphere-valued Gauss equality for the literal complex marking
in Theorem 1.5(2). Its equivalence with the older split finite/pole
statement is proved, including the nontrivial zero-coordinate case. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology
open scoped OnePoint ContDiff Manifold Classical

def sphereModelGauss (z : ℂ) : OnePoint ℂ :=
  if z+a0∈certifiedPeriodPair.lattice then ∞ else (g1 z : OnePoint ℂ)

def unitNormalValue {M : Set E3} (N : E3 → E3) (unit : ∀ x∈M, ‖N x‖=1)
    (x : M) : GaussUnitSphere :=
  ⟨N x,by simpa only [mem_sphere,dist_zero_right] using unit x x.property⟩

theorem sphere_gauss_of_marking_coordinates {M : Set E3} (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M)
    (hNc : ContinuousOn N M) (hN1 : ∀ x∈M, ‖N x‖=1)
    (hG : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint z hz)))=g1 z) ∧
      (z+a0∈certifiedPeriodPair.lattice → N (X (torusPoint z hz))=e3))
    (z : ℂ) (hz : z∉certifiedPeriodPair.lattice) :
    sphereGauss (unitNormalValue N hN1 (X (torusPoint z hz)))=sphereModelGauss z := by
  by_cases hp : z+a0∈certifiedPeriodPair.lattice
  · rw [sphereModelGauss,ite_eq_left hp]
    exact (sphereGauss_eq_infty_iff _).mpr ((hG z hz).2 hp)
  · rw [sphereModelGauss,ite_eq_right hp,sphereGauss_finite _
      (marking_normal_ne_north_off_pole N X hNc hN1 (fun w hw => (hG w hw).1) hz hp)]
    exact congrArg (fun g : ℂ => (g : OnePoint ℂ)) ((hG z hz).1 hp)

theorem marking_coordinates_of_sphere_gauss {M : Set E3} (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M) (hN1 : ∀ x∈M, ‖N x‖=1)
    (hG : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      sphereGauss (unitNormalValue N hN1 (X (torusPoint z hz)))=sphereModelGauss z)
    (z : ℂ) (hz : z∉certifiedPeriodPair.lattice) :
    (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint z hz)))=g1 z) ∧
    (z+a0∈certifiedPeriodPair.lattice → N (X (torusPoint z hz))=e3) := by
  constructor
  · intro hp
    have e := hG z hz
    rw [sphereModelGauss,ite_eq_right hp] at e
    have hn : N (X (torusPoint z hz))≠e3 := by
      intro h
      have hi := (sphereGauss_eq_infty_iff (unitNormalValue N hN1 (X (torusPoint z hz)))).mpr h
      rw [hi] at e
      exact OnePoint.infty_ne_coe _ e
    rw [sphereGauss_finite _ hn] at e
    exact OnePoint.coe_injective e
  · intro hp
    have e := hG z hz
    rw [sphereModelGauss,ite_eq_left hp] at e
    exact (sphereGauss_eq_infty_iff _).mp e

/-- The same N, induced complex structure, biholomorphism, normalized
basepoint, and holomorphic one-point compactification as Theorem 1.5(2),
now with one actual equality of maps to OnePoint ℂ at all regular points
of the surface, including every zero and pole of the Gauss map. -/
def HasSphereComplexMarking (M : Set E3) : Prop :=
  ∃ (N : E3 → E3) (S : ChartedSpace ℂ M), ContinuousOn N M ∧
    ∃ unit : ∀ x∈M, ‖N x‖=1, IsComplexStructureOf M N S ∧
    letI := S
    ∃ X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M,
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm ∧
      ((X onePt : M) : E3)=0 ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),
        sphereGauss (unitNormalValue N unit (X (torusPoint z hz)))=sphereModelGauss z) ∧
      ∃ T : ChartedSpace ℂ (OnePoint M),
        letI := T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
        ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) ∧
        ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M,
          ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Xbar ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Xbar.symm ∧
          Xbar 0=OnePoint.infty ∧ ∀ q, Xbar q.1=((X q : M) : OnePoint M)

theorem hasComplexMarking_iff_sphere {M : Set E3} :
    HasComplexMarking M ↔ HasSphereComplexMarking M := by
  constructor
  · rintro ⟨N,S,hNc,hN1,hS,X,hX,hXi,h0,hG,hbar⟩
    exact ⟨N,S,hNc,hN1,hS,X,hX,hXi,h0,
      sphere_gauss_of_marking_coordinates N X hNc hN1 hG,hbar⟩
  · rintro ⟨N,S,hNc,hN1,hS,X,hX,hXi,h0,hG,hbar⟩
    exact ⟨N,S,hNc,hN1,hS,X,hX,hXi,h0,
      marking_coordinates_of_sphere_gauss N X hN1 hG,hbar⟩

def Theorem15Part2Sphere : Prop :=
  ∀ (M H Z ℓ : Set E3), InClassC M → IsClassCData M H Z ℓ →
    (∃ U : E3 ≃ᵢ E3, U '' Z=x3Axis ∧ U '' ℓ=x1Axis) ∧
    ∀ U : E3 ≃ᵢ E3, U '' Z=x3Axis → U '' ℓ=x1Axis →
      (∃ p : ℝ, InStandardPosition (U '' M) p) ∧ HasSphereComplexMarking (U '' M)

theorem theorem15Part2_iff_sphere : Theorem15Part2 ↔ Theorem15Part2Sphere := by
  simp only [Theorem15Part2,Theorem15Part2Sphere,hasComplexMarking_iff_sphere]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sphere_gauss_of_marking_coordinates
#print axioms TwoAxisHelicoid.Paper.hasComplexMarking_iff_sphere
#print axioms TwoAxisHelicoid.Paper.theorem15Part2_iff_sphere
