import TwoAxisHelicoid.IntegerBranchByContactAndSpin
import TwoAxisHelicoid.HarmonicBasicDataRecognition
import TwoAxisHelicoid.PaperModelIntegralFormula

/-! Definition-Theorem 12.1(2), for every actual centered normal-form map.
The scalar in the conclusion is exactly the scalar in its height form,
not a separately chosen similarity ratio. Neither m=1 nor a closed
period equation is a premise. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
attribute [local irreducible] coordinateData
set_option maxHeartbeats 1200000

/-- Pointwise rigidity with the prescribed height coefficient. -/
theorem centered_normal_form_eq_model {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1)
    (hc : c≠0) (m : ℤ) {X : ℂ → Fin 3 → ℝ}
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (inj : Function.Injective (harmonicTorusImmersion hX))
    (hh : ∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=coordinateData t a c ht z 2)
    (hg : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z)
    (center : X 1=0) :
    m=1 ∧ t=t0 ∧ a=a0 ∧ ∀ z∉(rhombicPeriodPair t ht).lattice, X z=c • X0global z := by
  have hm := integer_branch_one_by_contact_and_spin ht ha hc m hX inj hh hg
  subst m
  have basic (z : ℂ) (hz : z∉gaussLogPoleSet (rhombicPeriodPair t ht) a) :
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=1*thetaGauss t a 1 z := by
    simpa only [one_mul] using hg z hz
  have hh' (z : ℂ) (hz : z∉(rhombicPeriodPair t ht).lattice) :
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=
        I*c*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a) := by
    simpa [coordinateData] using hh z hz
  obtain ⟨et,ea⟩ := harmonic_basic_data_parameters_certified ht ha hc norm_one hX hh' basic
  have hd := harmonic_basic_gauss_data_has_coordinate_differential ht ha hc norm_one hX hh' basic
  have phase (z : ℂ) : phasedCoordinateData t a c ht 1 z=coordinateData t a c ht z := by
    funext j
    fin_cases j <;> simp [phasedCoordinateData,complexVerticalRotation]
  have d : HasTwoAxisHelicoidCoordinateDifferential X t a c ht := by
    intro z hz
    simpa only [phase] using hd z hz
  refine ⟨rfl,et,ea,?_⟩
  subst t
  subst a
  have d0 : HasTwoAxisHelicoidCoordinateDifferential X0global t0 a0 1 ht :=
    fun _ hz => X0global_differential_all hz
  obtain ⟨b,hb⟩ := actual_coordinate_primitives_unique_up_to_scale_translation ht one_ne_zero d0 d
  have hb0 : b=0 := by
    have h := hb 1 model_basepoint_not_lattice
    simpa only [center,X0global,sub_self,smul_zero,zero_add] using h.symm
  intro z hz
  simpa only [div_one,hb0,add_zero] using hb z hz

/-- Equality of the actual quotient images, with precisely the same c. -/
theorem centered_normal_form_image_eq_model {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1)
    (hc : c≠0) (m : ℤ) {X : ℂ → Fin 3 → ℝ}
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (inj : Function.Injective (harmonicTorusImmersion hX))
    (hh : ∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=coordinateData t a c ht z 2)
    (hg : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z)
    (center : X 1=0) :
    m=1 ∧ t=t0 ∧ a=a0 ∧
      range (coordinateToEuclidean ∘ harmonicTorusImmersion hX)=(fun x : E3 => c • x) '' paperM0 := by
  obtain ⟨hm,ht0,ha0,hpoint⟩ := centered_normal_form_eq_model ht ha hc m hX inj hh hg center
  refine ⟨hm,ht0,ha0,?_⟩
  subst t
  subst a
  change TwoAxisHarmonicConformalImmersion certifiedPeriodPair X at hX
  have heq : coordinateToEuclidean ∘ harmonicTorusImmersion hX=fun q => c • paperX0 q := by
    funext q
    obtain ⟨z,hz⟩ := Quotient.exists_rep q.1
    have hproj : periodTorusProjection certifiedPeriodPair z=q.1 := hz
    have hzn : z∉certifiedPeriodPair.lattice := fun h =>
      q.2 (hproj.symm.trans ((periodTorusProjection_eq_zero _ z).mpr h))
    have hq : q=⟨periodTorusProjection certifiedPeriodPair z,
        fun h => hzn ((periodTorusProjection_eq_zero _ z).mp h)⟩ := Subtype.ext hproj.symm
    rw [hq,Function.comp_apply,harmonicTorusImmersion_projection hX hzn,hpoint z hzn]
    change coordinateToEuclidean (c • X0global z)=
      c • (coordinateToEuclidean (actualGlobalImmersion t0 a0 1 certifiedClosedParameters.height_pos z)-
        coordinateToEuclidean (actualGlobalImmersion t0 a0 1 certifiedClosedParameters.height_pos 1))
    rw [map_smul]
    congr 1
  change range (coordinateToEuclidean ∘ @harmonicTorusImmersion certifiedPeriodPair X hX)=
    (fun x : E3 => c • x) '' paperM0
  rw [heq]
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨paperX0 q,⟨q,rfl⟩,rfl⟩
  · rintro ⟨x,⟨q,rfl⟩,rfl⟩
    exact ⟨q,rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.centered_normal_form_eq_model
#print axioms TwoAxisHelicoid.Paper.centered_normal_form_image_eq_model
