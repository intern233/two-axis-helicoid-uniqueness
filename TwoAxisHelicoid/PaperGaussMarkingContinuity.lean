import TwoAxisHelicoid.PaperGaussSphere
import TwoAxisHelicoid.GaussDifferential
import TwoAxisHelicoid.LatticePoleSets
import TwoAxisHelicoid.PuncturedLatticePlane

/-! At a zero of the finite Gauss coordinate, totalized division alone
does not exclude the north pole. Actual continuity and the discrete zeros
of the paper's g₁ eliminate this ambiguity, without a new hypothesis on
the surface or on its marking. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology OnePoint Classical
set_option maxHeartbeats 1200000
attribute [local irreducible] thetaSigma thetaZeta thetaGauss

theorem continuous_finite_gauss_inverse {F : ℂ → E3} {g : ℂ → ℂ} {z : ℂ}
    (hF : ContinuousAt F z) (hg : ContinuousAt g z)
    (unit : ∀ᶠ w in 𝓝[≠] z, ‖F w‖=1)
    (coord : ∀ᶠ w in 𝓝[≠] z, stereoGauss (F w)=g w)
    (nonzero : ∀ᶠ w in 𝓝[≠] z, g w≠0) : F z=inverseStereoGauss (g z) := by
  have heq : F =ᶠ[𝓝[≠] z] fun w => inverseStereoGauss (g w) := by
    filter_upwards [unit,coord,nonzero] with w hw hc hn
    have north : F w≠e3 := by
      intro h
      apply hn
      rw [← hc,h]
      simp [stereoGauss,e3]
    rw [← hc]
    exact (inverseStereoGauss_stereoGauss hw north).symm
  have hfLimit : Tendsto F (𝓝[≠] z) (𝓝 (F z)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have hgLimit := (inverseStereoGauss_continuous.continuousAt.comp hg).tendsto.mono_left
    (show 𝓝[≠] z≤𝓝 z from nhdsWithin_le_nhds)
  exact tendsto_nhds_unique hfLimit ((tendsto_congr' heq).mpr hgLimit)

theorem g1_continuousAt_of_not_pole {z : ℂ} (hz : z∉certifiedPeriodPair.lattice)
    (hp : z+a0∉certifiedPeriodPair.lattice) : ContinuousAt g1 z := by
  have ht := certifiedClosedParameters.height_pos
  have hzeta := (thetaZeta_hasDerivAt_of_pos ht ht hz).continuousAt
  have hsm := (thetaSigma_analyticAt ht (z-a0)).continuousAt.comp (f := fun w : ℂ => w-a0)
    (continuousAt_id.sub_const (a0 : ℂ))
  have hsp := (thetaSigma_analyticAt ht (z+a0)).continuousAt.comp (f := fun w : ℂ => w+a0)
    (continuousAt_id.add_const (a0 : ℂ))
  have he := ((hzeta.const_mul (2*((a0 : ℂ)-1))).add
    (continuousAt_id.const_mul (2*thetaEtaExpression t0))).cexp
  have hn : thetaSigma t0 (z+a0)≠0 :=
    (thetaSigma_zero_iff_lattice_of_pos ht ht (z+a0)).not.mpr hp
  convert ((he.const_mul I).mul hsm).div hsp hn using 1
  funext w
  simp only [g1,thetaGauss,Int.cast_one,mul_one,Pi.div_apply,Pi.mul_apply,Pi.add_apply,
    Function.comp_apply,id_eq]

def markingNormalLift {M : Set E3} (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M) (z : ℂ) : E3 :=
  if hz : z∉certifiedPeriodPair.lattice then N (X (torusPoint z hz)) else 0

theorem markingNormalLift_continuousAt {M : Set E3} (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M) (hN : ContinuousOn N M)
    {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) : ContinuousAt (markingNormalLift N X) z := by
  have hF : Continuous (fun w : PuncturedLatticePlane certifiedPeriodPair =>
      N (X (puncturedPlaneProjection certifiedPeriodPair w))) :=
    hN.domRestrict.comp (X.continuous.comp (puncturedPlaneProjection_continuous certifiedPeriodPair))
  have hc : ContinuousOn (markingNormalLift N X) (certifiedPeriodPair.lattice : Set ℂ)ᶜ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun w : PuncturedLatticePlane certifiedPeriodPair => markingNormalLift N X w)
    have heq : (fun w : PuncturedLatticePlane certifiedPeriodPair => markingNormalLift N X w)=
        (fun w => N (X (puncturedPlaneProjection certifiedPeriodPair w))) := by
      funext w
      simp only [markingNormalLift,dite_eq_left w.property]
      rfl
    rw [heq]
    exact hF
  exact hc.continuousAt (certifiedPeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hz)

/-- Every witness of the existing marking predicate already has the
correct finite Gauss value, including at the zeros of g₁. No extra
non-north assumption is added to the marking. -/
theorem marking_normal_eq_inverse_gauss {M : Set E3} (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M)
    (hNc : ContinuousOn N M) (hN1 : ∀ x∈M, ‖N x‖=1)
    (hG : ∀ w (hw : w∉certifiedPeriodPair.lattice),
      w+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint w hw)))=g1 w)
    {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) (hp : z+a0∉certifiedPeriodPair.lattice) :
    N (X (torusPoint z hz))=inverseStereoGauss (g1 z) := by
  let A : Set ℂ := {0,(a0 : ℂ),-(a0 : ℂ)}
  have finite : A.Finite := by simp [A]
  have avoid := latticePoleSet_punctured_avoids certifiedPeriodPair finite z
  have regular : ∀ᶠ w in 𝓝[≠] z,
      w∉certifiedPeriodPair.lattice ∧ w-a0∉certifiedPeriodPair.lattice ∧
        w+a0∉certifiedPeriodPair.lattice := by
    filter_upwards [avoid] with w hw
    refine ⟨fun h => hw ⟨0,by simp [A],by simpa using h⟩,
      fun h => hw ⟨(a0 : ℂ),by simp [A],h⟩,
      fun h => hw ⟨-(a0 : ℂ),by simp [A],by simpa using h⟩⟩
  have h := continuous_finite_gauss_inverse
    (markingNormalLift_continuousAt N X hNc hz) (g1_continuousAt_of_not_pole hz hp)
    (by
      filter_upwards [regular] with w hw
      simp only [markingNormalLift,dite_eq_left hw.1]
      exact hN1 _ (X (torusPoint w hw.1)).property)
    (by
      filter_upwards [regular] with w hw
      simp only [markingNormalLift,dite_eq_left hw.1]
      exact hG w hw.1 hw.2.2)
    (by
      filter_upwards [regular] with w hw
      exact thetaGauss_ne_zero certifiedClosedParameters.height_pos a0 1 hw.2.1 hw.2.2)
  simpa only [markingNormalLift,dite_eq_left hz] using h

theorem marking_normal_ne_north_off_pole {M : Set E3} (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M)
    (hNc : ContinuousOn N M) (hN1 : ∀ x∈M, ‖N x‖=1)
    (hG : ∀ w (hw : w∉certifiedPeriodPair.lattice),
      w+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint w hw)))=g1 w)
    {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) (hp : z+a0∉certifiedPeriodPair.lattice) :
    N (X (torusPoint z hz))≠e3 := by
  rw [marking_normal_eq_inverse_gauss N X hNc hN1 hG hz hp]
  exact inverseStereoGauss_ne_north _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marking_normal_eq_inverse_gauss
#print axioms TwoAxisHelicoid.Paper.marking_normal_ne_north_off_pole
