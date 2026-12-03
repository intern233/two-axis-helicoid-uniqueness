import TwoAxisHelicoid.PaperGaussFlatProjection
import TwoAxisHelicoid.AlignedEndDoublePoles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ComplexConjugate

/-- A finite unit extension of the actual stereographic Gauss map on a height
double-pole end forces a finite limit of a real unit horizontal projection
of the original immersion. The two true coordinate potentials kill its residue. -/
theorem horizontal_limit_of_extended_unit_gauss (Y : ℂ → Fin 3 → ℝ) {G : ℂ → ℂ}
    (aG : AnalyticAt ℂ G 0) (unit : G 0 * conj (G 0) = 1)
    (ge : G =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussMap Y)
    (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z))
    (hh : MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0)
    (ho : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ))
    (P : Fin 3 → ℂ → ℂ) (dp : ∀ j : Fin 3, ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (P j z).re = Y z j ∧ HasDerivAt (P j) (immersionComplexCoefficient Y z j) z) :
    ∃ (a b l : ℝ), a^2+b^2=1 ∧ Tendsto (fun z => a*Y z 0 + b*Y z 1) (𝓝[≠] (0:ℂ)) (𝓝 l) := by
  let H := fun z => immersionComplexCoefficient Y z 2
  let a := (G 0).re
  let b := (G 0).im
  let q := fun z : ℂ => (G 0/G z - conj (G 0)*G z)/2
  obtain ⟨aq,q0,project⟩ := horizontal_projection_vanishes_for_unit_gauss aG unit
  obtain ⟨u,au,un,fac⟩ := (meromorphicOrderAt_eq_int_iff hh).mp ho
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z = u z / z^2 := by
    filter_upwards [fac] with z h
    simpa [H,sub_zero,smul_eq_mul,zpow_neg,div_eq_mul_inv,mul_comm] using h
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  let A := fun z : ℂ => (a:ℂ)*P 0 z + (b:ℂ)*P 1 z
  let v := fun z : ℂ => q z * u z
  have derivA : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt A (v z/z^2) z := by
    filter_upwards [dp 0,dp 1,hn,ge,he,never] with z p0 p1 n eq h nz
    have e := project (immersionComplexCoefficient Y z) z n nz eq.symm
    have d := (p0.2.const_mul (a:ℂ)).add (p1.2.const_mul (b:ℂ))
    have p : (a:ℂ)*immersionComplexCoefficient Y z 0+(b:ℂ)*immersionComplexCoefficient Y z 1 = v z/z^2 := by
      change _ = q z*H z at e
      rw [e,h]
      dsimp [v]
      ring
    exact p ▸ d
  obtain ⟨J,aJ,j⟩ := single_valued_potential_of_quadratically_bounded_derivative (aq.mul au) derivA
  have v0 : v 0 = 0 := by change q 0*u 0=0; rw [show q 0=0 from q0,zero_mul]
  have val : (fun z => a*Y z 0+b*Y z 1) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (J z).re) := by
    filter_upwards [j,dp 0,dp 1] with z e p0 p1
    change A z = -(v 0)/z+J z at e
    rw [v0,neg_zero,zero_div,zero_add] at e
    simpa only [A,add_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,p0.1,p1.1] using congrArg re e
  have norm : a^2+b^2=1 := by
    have u := congrArg re unit
    simpa [a,b,Complex.mul_re,pow_two] using u
  exact ⟨a,b,(J 0).re,norm,((continuous_re.continuousAt.comp aJ.continuousAt).tendsto.mono_left
    nhdsWithin_le_nhds).congr' val.symm⟩

end TwoAxisHelicoid.Paper
