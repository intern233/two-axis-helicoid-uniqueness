import TwoAxisHelicoid.PaperHelicoidAxisTangent
import TwoAxisHelicoid.PaperGaussIntegerFamily
import TwoAxisHelicoid.ImaginaryAxisHeightDiffeomorphism

/-! Equality of the actual immersion and H_p tangent planes, with
relative phase computed from the same height and the same Gauss map. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
set_option maxHeartbeats 2200000

theorem harmonic_axis_physical_tangency {t a c p:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (hc:c≠0) (hp:p≠0) (m:ℤ)
    {X:ℂ → Fin 3 → ℝ} (hX:TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (height:∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=
        I*c*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a))
    (gauss:∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z)
    (center:X 1=0) {φ δ:ℝ → ℝ}
    (lift:∀ y∈Ioo (0:ℝ) (2*t),thetaGauss t a m (I*y)=exp (I*(φ y:ℂ)))
    (relative:∀ y∈Ioo (0:ℝ) (2*t),δ y=φ y-X (I*y) 2/p)
    {y:ℝ} (hy:y∈Ioo (0:ℝ) (2*t)) :
    range (fderiv ℝ (coordinateToEuclidean ∘ X) (I*y))=
      range (fderiv ℝ (helicoidMap p) (0,X (I*y) 2/p)) ↔
        ∃ n:ℤ,δ y-δ t=(n:ℝ)*Real.pi := by
  let L:=rhombicPeriodPair t ht
  have regular:=(integerAxis_regular_points ht ha hy)
  have off: I*(y:ℂ)∉gaussLogPoleSet L a:=(not_mem_gaussLogPoleSet _ _ _).mpr regular
  have hd:=harmonic_integer_gauss_data_has_coordinate_differential ht ha hc m hX height gauss _ off
  have hn:coordinateData t a c ht (I*y) 2≠0:=by
    have h:=null_height_nonzero_away_pair ht ha
      (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hc)) height off
    simpa [height _ regular.1,coordinateData] using h
  have tangent:range (fderiv ℝ (coordinateToEuclidean ∘ X) (I*y))=
      coordinateToEuclidean '' verticalGaussPlane (thetaGauss t a m (I*y)):=by
    rw [(coordinateToEuclidean.hasFDerivAt.comp (I*(y:ℂ)) hd).fderiv]
    change range (coordinateToEuclidean ∘ nullRealDerivative
      (weierstrassTriple (thetaGauss t a m (I*y)) (coordinateData t a c ht (I*y) 2)))=_
    rw [range_comp,weierstrass_unit_gauss_tangent_range (thetaGauss_axis_normSq ht ha m hy) hn]
  have htJ:t∈Ioo (0:ℝ) (2*t):=⟨ht,by linarith⟩
  have midpoint:thetaGauss t a m (I*t)=I:=by
    have off1:(1:ℂ)∉L.lattice:=real_not_mem_rhombic_lattice_of_pos ht (by norm_num) (by norm_num)
    have period:=paper_thetaGauss_add_lattice (a:=a) ht m off1
      (L.lattice.sub_mem L.ω₂_mem_lattice L.ω₁_mem_lattice)
    have e:(1:ℂ)+(L.ω₂-L.ω₁)=I*t:=by dsimp [L,rhombicPeriodPair];ring
    rw [e,paper_thetaGauss_one ht ha m] at period
    exact period
  have midexp:exp (I*(φ t:ℂ))=I:=(lift t htJ).symm.trans midpoint
  have midheight:X (I*t) 2=0:=by
    rw [(harmonic_imaginary_axis_center ht ha hX center).2]
    rfl
  have helicoid:I*exp (I*((X (I*y) 2/p:ℝ):ℂ))=
      exp (I*((φ t+X (I*y) 2/p:ℝ):ℂ)):=by
    calc
      I*exp (I*((X (I*y) 2/p:ℝ):ℂ))=
          exp (I*(φ t:ℂ))*exp (I*((X (I*y) 2/p:ℝ):ℂ)):=
        congrArg (fun v:ℂ=>v*exp (I*((X (I*y) 2/p:ℝ):ℂ))) midexp.symm
      _=exp (I*((φ t+X (I*y) 2/p:ℝ):ℂ)):=by
        rw [← exp_add]
        congr 1
        push_cast
        ring
  have inj:Function.Injective coordinateToEuclidean:=by
    intro v w h
    exact congrArg (fun x:E3=>WithLp.ofLp x) h
  rw [tangent,paper_helicoid_axis_tangent hp,inj.image_injective.eq_iff,
    lift y hy,helicoid,vertical_phase_plane_iff]
  have difference:φ y-(φ t+X (I*y) 2/p)=δ y-δ t:=by
    rw [relative y hy,relative t htJ,midheight]
    ring
  rw [difference]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_axis_physical_tangency
