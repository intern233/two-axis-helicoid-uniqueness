import TwoAxisHelicoid.CatenoidLeafCoordinates
import TwoAxisHelicoid.ScaledCatenoidMinimal
import TwoAxisHelicoid.MinimalFoliationContact

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

theorem catenoidThinCone_smul_iff {s : ℝ} (positive : 0<s) (P : Fin 3 → ℝ) :
    s • P∈CatenoidThinCone ↔ P∈CatenoidThinCone := by
  change (0<catenoidSpatialRadius (s • P) ∧ |s*P 2|<catenoidSpatialRadius (s • P)/10) ↔ _
  rw [catenoidSpatialRadius_smul,abs_mul,abs_of_pos positive]
  change (0<s*catenoidSpatialRadius P ∧ s*|P 2|<s*catenoidSpatialRadius P/10) ↔
    (0<catenoidSpatialRadius P ∧ |P 2|<catenoidSpatialRadius P/10)
  constructor
  · rintro ⟨radius,thin⟩
    constructor <;> nlinarith
  · rintro ⟨radius,thin⟩
    constructor
    · exact mul_pos positive radius
    · nlinarith [mul_pos positive (sub_pos.mpr thin)]

/-- On an actual regular harmonic conformal surface in the thin cone,
an extremum of the catenoid leaf parameter is necessarily a locally
constant leaf parameter. No comparison principle is assumed. -/
theorem minimal_surface_catenoid_parameter_no_nontrivial_extremum
    {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hx : ∀ᶠ w in 𝓝 z, (∀ j, HarmonicAt (fun u => X u j) w) ∧ ConformalCoordinateDerivatives X w)
    (regular : Function.Injective (fderiv ℝ X z)) (inside : X z∈CatenoidThinCone)
    (extremum : IsLocalMin (catenoidLeafScale ∘ X) z ∨ IsLocalMax (catenoidLeafScale ∘ X) z) :
    ∀ᶠ w in 𝓝 z, catenoidLeafScale (X w)=catenoidLeafScale (X z) := by
  let a := catenoidLeafScale (X z)
  obtain ⟨positive,b,band,meet⟩ := catenoidThinCone_actual_leaf inside
  have bc : standardCatenoid b∈CatenoidThinCone :=
    (catenoidThinCone_smul_iff positive _).mp (meet ▸ inside)
  let V := {v : ℂ | |v.re|<1/2 ∧ standardCatenoid v∈CatenoidThinCone}
  have vn : V∈𝓝 b := by
    have first : ∀ᶠ v in 𝓝 b, |v.re|<1/2 :=
      Complex.continuous_re.continuousAt.abs.eventually_lt continuousAt_const band
    have second : ∀ᶠ v in 𝓝 b, standardCatenoid v∈CatenoidThinCone :=
      (standardCatenoid_regular_minimal.1 b (mem_univ _)).continuousAt
        (catenoidThinCone_open.mem_nhds bc)
    exact first.and second
  have leaf (s : ℝ) (sin : s∈Ioi 0) (v : ℂ) (vin : v∈V) :
      catenoidLeafScale (s • standardCatenoid v)=s :=
    catenoidLeafScale_on_leaf sin vin.1 ((catenoidThinCone_smul_iff sin _).mpr vin.2)
  have geometric : ∀ᶠ v in 𝓝 b,
      (∀ j, HarmonicAt (fun w => (a • standardCatenoid w) j) v) ∧
        ConformalCoordinateDerivatives (fun w => a • standardCatenoid w) v := by
    apply Filter.Eventually.of_forall
    intro v
    have data := scaled_catenoid_minimal_data positive.ne' v
    exact ⟨fun j => data.1.comp_CLM (ContinuousLinearMap.proj j),data.2.1⟩
  apply minimal_foliation_one_sided_contact (G:=fun p : ℝ × ℂ => p.1 • standardCatenoid p.2)
    (f:=catenoidLeafScale) meet hx (scaled_catenoid_family_analytic a b) geometric regular
    (scaled_catenoid_minimal_data positive.ne' b).2.2
    (isOpen_Ioi.mem_nhds positive) vn leaf
  exact extremum

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_surface_catenoid_parameter_no_nontrivial_extremum
