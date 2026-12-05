import TwoAxisHelicoid.PaperRadialIntegralDivergenceOfContinuousProfilesSurvivesMovingTheFiniteBasePointAndPointwiseDominationOnThePositiveHalfLine
import TwoAxisHelicoid.PaperEachQuadraticAngularHornContainsAllUnitLogarithmicNeighborhoodsOfAnEntireTranslatedStrictlySuperlinearParabolicWedge
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Complex Metric
open scoped Topology Interval
theorem genuine_radial_separation_and_both_one_turn_gaps_diverge_at_every_start_on_each_common_quadrant_ray
    {L R k:ℝ}(lp:0<L)(rp:0<R)(kn:k≠0)(f g A B:ℂ→ℝ)(cf:Continuous f)(cg:Continuous g)
    (ord:∀z:ℂ,0≤z.re → 0≤z.im/k → f (z+k • I)<g z ∧ g z<f z)
    (agree:∀z∈primaryQuadraticAngularHorn L,0≤z.im/k → A z=f z ∧ B z=g z)
    (div:∀θ:ℝ,∃X≥(2:ℝ),∀x>X,Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,(A ⟨x+s,θ⟩/R-B ⟨x+s,θ⟩/R)) atTop atTop)
    (x θ:ℝ)(q:0≤θ/k):
    Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,f ⟨x+s,θ⟩-g ⟨x+s,θ⟩) atTop atTop ∧
    ∀h∈({f,g}:Set (ℂ→ℝ)),Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,h ⟨x+s,θ⟩-h ((⟨x+s,θ⟩:ℂ)+k • I)) atTop atTop:=by
  have cont(β:ℝ):Continuous (fun u:ℝ=>(⟨u,β⟩:ℂ)):=by
    have eq:(fun u:ℝ=>(⟨u,β⟩:ℂ))=(fun u:ℝ=>(u:ℂ)+(β:ℂ)*I):=by funext u;apply Complex.ext <;> simp
    rw [eq]
    exact Complex.continuous_ofReal.add continuous_const
  have inter(β:ℝ)(bq:0≤β/k)(y:ℝ):
      Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,f ⟨y+s,β⟩-g ⟨y+s,β⟩) atTop atTop:=by
    obtain ⟨X,xx,tail⟩:=div β
    obtain ⟨V,v2,buf⟩:=an_entire_strictly_superlinear_parabolic_wedge_together_with_all_its_translated_unit_logarithmic_disks_fits_inside_every_quadratic_angular_horn lp β
    let a:=max X V+1
    have xa:X<a:=lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    have va:V<a:=lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    have pair(u:ℝ)(uz:a≤u):A ⟨u,β⟩=f ⟨u,β⟩ ∧ B ⟨u,β⟩=g ⟨u,β⟩:=by
      have vp:0<u:=by linarith
      have w:(u:ℂ)∈parabolicWedge V (1/2):=⟨va.trans_le uz,by simpa using (Real.rpow_pos_of_pos vp (1+(1/2:ℝ)))⟩
      have hz:=buf (u:ℂ) w (mem_closedBall_self (zero_le_one : (0:ℝ)≤1))
      have e:(u:ℂ)+(β:ℂ)*I=⟨u,β⟩:=by apply Complex.ext <;> simp
      rw [e] at hz
      exact agree _ hz bq
    apply radial_integral_divergence_is_independent_of_finite_start (fun u=>f ⟨u,β⟩-g ⟨u,β⟩) ((cf.comp (cont β)).sub (cg.comp (cont β))) (a:=a) _ y
    have mult:=(tail a xa).const_mul_atTop rp
    apply mult.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    change R*(∫s in (0:ℝ)..r,(A ⟨a+s,β⟩/R-B ⟨a+s,β⟩/R))=_
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    obtain ⟨e₁,e₂⟩:=pair (a+s) (le_add_of_nonneg_right hs.1)
    simp only [e₁,e₂]
    field_simp
  refine ⟨inter θ q x,?_⟩
  have shift(u:ℝ):(⟨u,θ⟩:ℂ)+k • I=⟨u,θ+k⟩:=by apply Complex.ext <;> simp
  intro h mem
  rcases Set.mem_insert_iff.mp mem with rfl|mem
  · apply radial_integral_divergence_of_eventual_domination (fun u=>h ⟨u,θ⟩-g ⟨u,θ⟩) _ ((cf.comp (cont θ)).sub (cg.comp (cont θ)))
      ((cf.comp (cont θ)).sub (cf.comp ((cont θ).add continuous_const))) (a:=0) _ (inter θ q 0) x
    intro u hu
    exact sub_le_sub_left (ord ⟨u,θ⟩ hu q).1.le _
  · obtain rfl:=Set.mem_singleton_iff.mp mem
    have more:0≤(θ+k)/k:=by rw [add_div,div_self kn];linarith
    apply radial_integral_divergence_of_eventual_domination (fun u=>f ⟨u,θ+k⟩-h ⟨u,θ+k⟩) _ ((cf.comp (cont (θ+k))).sub (cg.comp (cont (θ+k))))
      ((cg.comp (cont θ)).sub (cg.comp ((cont θ).add continuous_const))) (a:=0) _ (inter (θ+k) more 0) x
    intro u hu
    change f ⟨u,θ+k⟩-h ⟨u,θ+k⟩≤h ⟨u,θ⟩-h ((⟨u,θ⟩:ℂ)+k • I)
    rw [←shift u]
    exact sub_le_sub_right (ord ⟨u,θ⟩ hu q).1.le _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_radial_separation_and_both_one_turn_gaps_diverge_at_every_start_on_each_common_quadrant_ray
