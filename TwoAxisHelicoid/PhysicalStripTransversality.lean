import TwoAxisHelicoid.PhysicalStripRadiusLevels
import TwoAxisHelicoid.VerticalHorizontalTangentOrientation
import TwoAxisHelicoid.MeasuredGaussHorizontalDirection

namespace TwoAxisHelicoid
open Complex Set Topology
open scoped RealInnerProductSpace ComplexConjugate

/-- The two measured radial inequalities for the actual Cartesian
projection give the inward/outward inequalities for the same horizontal
level direction on opposite cylinder sides. -/
theorem physical_strip_wall_transversality {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (A : StripRadiusLevelGraphs (fun i x t => spatialGraphProjection 0 1 (Y (stripHeightPoint i x t))) (-h) h R)
    (data : ∀ z : ℂ, R<‖z‖ →
      ComplexNull (immersionComplexCoefficient Y z) ∧ immersionComplexCoefficient Y z 2≠0 ∧
      HasFDerivAt Y (nullRealDerivative (weierstrassTriple (immersionGaussMap Y z) 1)) z)
    {x : ℝ} (hx : x∈Icc (-h) h) :
    let p := stripHeightPoint false x (A.crossing false x)
    let q := stripHeightPoint true x (A.crossing true x)
    0 < inner ℝ (-spatialGraphProjection 0 1 (Y p)) (horizontalLevelDirection Y p) ∧
    0 < inner ℝ (spatialGraphProjection 0 1 (Y q)) (horizontalLevelDirection Y q) := by
  let z (i : Bool) := stripHeightPoint i x (A.crossing i x)
  let g (i : Bool) := immersionGaussMap Y (z i)
  let v (i : Bool) := stripOutwardDirection i
  let W (i : Bool) (t : ℝ) := spatialGraphProjection 0 1 (Y (stripHeightPoint i x t))
  have outer (i : Bool) : R<‖z i‖ := by
    have e := abs_im_le_norm (z i)
    change |(stripHeightPoint i x (A.crossing i x)).im|≤_ at e
    rw [(strip_height_point_parts _ _ _).2] at e
    have h := A.outer i x hx
    cases i <;> exact h.1.trans_le (by simpa [abs_of_pos h.2] using e)
  have reg (i : Bool) := data (z i) (outer i)
  have non (i : Bool) : g i≠0 := nullGauss_ne_zero_of_height (reg i).1 (reg i).2.1
  have tan (i : Bool) : horizontalLevelDirection Y (z i)=I*((2/(1+normSq (g i)):ℝ):ℂ)*g i :=
    measured_gauss_horizontal_level_direction (reg i).2.2.differentiableAt (reg i).1 (reg i).2.1
  have dv (i : Bool) : deriv (W i) (A.crossing i x)=(conj (v i/g i)-v i*g i)/2 := by
    have dr : HasDerivAt (stripHeightPoint i x) (v i) (A.crossing i x) := by
      change HasDerivAt (fun t : ℝ => (x:ℂ)+(t:ℂ)*v i) (v i) (A.crossing i x)
      simpa using! ((Complex.ofRealCLM.hasDerivAt (x:=A.crossing i x)).mul_const (v i)).const_add (x:ℂ)
    rw [← weierstrass_horizontal_velocity (g i) (v i)]
    have dy : HasDerivAt (Y ∘ stripHeightPoint i x) (nullRealDerivative (weierstrassTriple (g i) 1) (v i)) (A.crossing i x) :=
      (reg i).2.2.comp_hasDerivAt (A.crossing i x) dr
    exact ((spatialGraphProjection 0 1).hasFDerivAt.comp_hasDerivAt (A.crossing i x) dy).deriv
  obtain ⟨k,kp,kval,_⟩ := vertical_horizontal_tangent_orientation (non false)
  obtain ⟨l,lp,_,lval⟩ := vertical_horizontal_tangent_orientation (non true)
  have dvFalse : deriv (W false) (A.crossing false x)= -(k • horizontalLevelDirection Y (z false)) := by
    rw [dv,tan]
    exact kval
  have dvTrue : deriv (W true) (A.crossing true x)=l • horizontalLevelDirection Y (z true) := by
    rw [dv,tan]
    exact lval
  exact outward_radial_tangent_signs kp lp dvFalse dvTrue (A.outward false x hx) (A.outward true x hx)

end TwoAxisHelicoid
