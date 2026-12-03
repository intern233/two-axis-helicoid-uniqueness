import TwoAxisHelicoid.PaperUnitGaussHeightLimit
import TwoAxisHelicoid.EuclideanCoordinateArea

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ComplexConjugate RealInnerProductSpace

/-- A finite nonzero Gauss value gives an actual nonzero spatial direction
whose projection of the immersed end has a finite limit.  The coefficient
of the possible logarithmic term vanishes by single-valuedness of the
three coordinate primitives. -/
theorem spatial_limit_of_extended_nonzero_gauss (Y : ℂ → Fin 3 → ℝ) {G : ℂ → ℂ}
    (aG : AnalyticAt ℂ G 0) (nz : G 0 ≠ 0)
    (ge : G =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussMap Y)
    (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z))
    (hh : MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0)
    (ho : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ))
    (P : Fin 3 → ℂ → ℂ) (dp : ∀ j : Fin 3, ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (P j z).re = Y z j ∧ HasDerivAt (P j) (immersionComplexCoefficient Y z j) z) :
    ∃ (V : EuclideanSpace ℝ (Fin 3)) (l : ℝ), V ≠ 0 ∧
      Tendsto (fun z => ⟪V, coordinateToEuclidean (Y z)⟫) (𝓝[≠] (0:ℂ)) (𝓝 l) := by
  let H := fun z => immersionComplexCoefficient Y z 2
  let a := (G 0).re
  let b := (G 0).im
  let c := (Complex.normSq (G 0)-1)/2
  let q := fun z : ℂ => (G 0/G z - conj (G 0)*G z)/2 + (c:ℂ)
  have aq : AnalyticAt ℂ q 0 :=
    (((analyticAt_const.div aG nz).sub (analyticAt_const.mul aG)).div analyticAt_const (by norm_num)).add analyticAt_const
  have q0 : q 0 = 0 := by
    dsimp only [q,c]
    rw [div_self nz,mul_comm (conj _),Complex.mul_conj]
    push_cast
    ring
  obtain ⟨u,au,_,fac⟩ := (meromorphicOrderAt_eq_int_iff hh).mp ho
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z = u z / z^2 := by
    filter_upwards [fac] with z h
    simpa [H,sub_zero,smul_eq_mul,zpow_neg,div_eq_mul_inv,mul_comm] using h
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  let A := fun z : ℂ => (a:ℂ)*P 0 z + (b:ℂ)*P 1 z + (c:ℂ)*P 2 z
  let v := fun z : ℂ => q z * u z
  have derivA : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt A (v z/z^2) z := by
    filter_upwards [dp 0,dp 1,dp 2,hn,ge,he,never] with z p0 p1 p2 n eq h non
    let p := immersionComplexCoefficient Y z
    obtain ⟨x,y⟩ := null_gauss_reconstruct n non
    have pair : (a:ℂ)+(b:ℂ)*I = G 0 := Complex.re_add_im _
    have other : (a:ℂ)-(b:ℂ)*I = conj (G 0) := by
      apply Complex.ext <;> simp [a,b,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    have eqg : nullGauss p = G z := eq.symm
    have e : (a:ℂ)*p 0+(b:ℂ)*p 1+(c:ℂ)*p 2 = q z*H z := by
      change _ = _*p 2
      change _ = p 0 at x
      change _ = p 1 at y
      rw [← x,← y,eqg]
      dsimp only [q]
      rw [←other,←pair]
      dsimp only [p]
      simp only [div_eq_mul_inv]
      ring
    have d := ((p0.2.const_mul (a:ℂ)).add (p1.2.const_mul (b:ℂ))).add (p2.2.const_mul (c:ℂ))
    have e' : (a:ℂ)*p 0+(b:ℂ)*p 1+(c:ℂ)*p 2 = v z/z^2 := by
      rw [e,h]
      dsimp [v]
      ring
    exact e' ▸ d
  obtain ⟨J,aJ,j⟩ := single_valued_potential_of_quadratically_bounded_derivative (aq.mul au) derivA
  have v0 : v 0 = 0 := by change q 0*u 0=0; rw [q0,zero_mul]
  let V := coordinateToEuclidean ![a,b,c]
  have non : V ≠ 0 := by
    intro e
    have i0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have i1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    apply nz
    exact Complex.ext (by simpa [V,coordinateToEuclidean_apply,a] using i0)
      (by simpa [V,coordinateToEuclidean_apply,b] using i1)
  have val : (fun z => ⟪V, coordinateToEuclidean (Y z)⟫) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (J z).re) := by
    filter_upwards [j,dp 0,dp 1,dp 2] with z e p0 p1 p2
    change A z = -(v 0)/z+J z at e
    rw [v0,neg_zero,zero_div,zero_add] at e
    rw [show ⟪V,coordinateToEuclidean (Y z)⟫= _ from
      coordinate_euclidean_inner ![a,b,c] (Y z)]
    simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
    change a*Y z 0+b*Y z 1+c*Y z 2=(J z).re
    simpa only [A,add_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,p0.1,p1.1,p2.1] using congrArg re e
  exact ⟨V,(J 0).re,non,((continuous_re.continuousAt.comp aJ.continuousAt).tendsto.mono_left
    nhdsWithin_le_nhds).congr' val.symm⟩

end TwoAxisHelicoid.Paper
