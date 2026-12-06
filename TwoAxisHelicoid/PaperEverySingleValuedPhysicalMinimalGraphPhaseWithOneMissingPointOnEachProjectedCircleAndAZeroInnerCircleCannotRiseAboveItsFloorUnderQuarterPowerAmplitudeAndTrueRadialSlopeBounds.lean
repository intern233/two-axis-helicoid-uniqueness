import TwoAxisHelicoid.PaperASinglePositiveTrueHeightMarkOutsideAVanishingInnerCircleIsImpossibleForTheSquaredCutoffLogarithmicFluxUnderQuarterPowerGrowthOneMissingPointPerCircleAndTheTrueWeightedDirichletIdentity
import TwoAxisHelicoid.PaperInTheEntireTrueSquaredCutoffFluxIdentitiesOfAnOpenMinimalLogGraphPhaseThePhysicalAreaWeightCanBeChosenContinuousAndUniformlyEllipticThroughEveryMissingFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff

/-- Exact single-sheet exterior graph test, stated for a Cartesian height
extended arbitrarily off its physical domain. Its genuine pullback via
exp has automatically periodic cutoffs, derivatives and angular flux.
A raised inner cutoff and the lower reset at the missing graph wall
remove any smooth-boundary hypothesis. -/
theorem a_single_physical_minimal_graph_phase_with_a_missing_point_on_each_circle_and_a_zero_inner_circle_does_not_rise_above_its_raised_floor_under_quarter_power_bounds
    {B:Set ℂ}(op:IsOpen B)(u:ℂ→ℝ){A x₀ c b d K:ℝ}(start:A<x₀)(bd:b<d)(cd:c≤d)(kp:0≤K):
    let Ω:=exp ⁻¹' B
    let h:=u ∘ exp
    (∀z∈Ω,ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z) →
    (∀z∈Ω,(Real.exp (-z.re)*fderiv ℝ h z 1)^2+(Real.exp (-z.re)*fderiv ℝ h z I)^2 ≤ 1/4) →
    (∀z:ℂ,A<z.re → z∉Ω → ∀ᶠ q in 𝓝 z,q∈Ω → h q≤b) →
    (∀x≥x₀,∃θ:ℝ,(⟨x,θ⟩:ℂ)∉Ω) →
    (∀θ:ℝ,(⟨x₀,θ⟩:ℂ)∉Ω) →
    (∀z∈Ω,x₀≤z.re → |h z-c|≤K*Real.exp (z.re/4) ∧ |fderiv ℝ h z 1|≤K*Real.exp (z.re/4)) →
    ∀z∈Ω,x₀<z.re → h z≤d:=by
  classical
  intro Ω h graph slope wall cut init bounds
  let a:=fun z:ℂ=>max (h z-d) 0
  let V:=Ω.indicator (fun z=>(a z)^2)
  let F:=Ω.indicator (fun z=>(a z)^3*sublinearSepLogFluxX h z)
  let G:=Ω.indicator (fun z=>(a z)^3*sublinearSepLogFluxY h z)
  have oo:IsOpen Ω:=op.preimage continuous_exp
  have ell(z:ℂ)(hz:z∈Ω):(5/6:ℝ)≤(sublinearSepLogWeight h z)⁻¹ ∧ (sublinearSepLogWeight h z)⁻¹≤1:=by
    have upper:sublinearSepLogWeight h z≤9/8:=graphAreaWeight_le_of_small (slope z hz)
    have lower:1≤ sublinearSepLogWeight h z:=graphAreaWeight_ge_one _ _
    have pos:0<sublinearSepLogWeight h z:=zero_lt_one.trans_le lower
    constructor
    · rw [←one_div,le_div_iff₀ pos];linarith only [upper]
    · exact inv_le_one_of_one_le₀ lower
  obtain ⟨w,data⟩:=every_raised_squared_physical_height_cutoff_has_a_continuous_uniformly_elliptic_weight_on_the_whole_exterior_cylinder_with_the_exact_original_flux_and_dirichlet_identities (U:={z:ℂ|A<z.re}) oo h b d (5/6) bd (by norm_num) graph ell wall
  let shift:ℂ:=2*Real.pi*I
  have sr:shift.re=0:=by simp [shift]
  have expPer(z:ℂ):exp (z+shift)=exp z:=exp_periodic z
  have hp:(fun z:ℂ=>h (z+shift))=h:=funext fun z=>congrArg u (expPer z)
  have yp(z:ℂ):sublinearSepLogFluxY h (z+shift)=sublinearSepLogFluxY h z:=by
    have eq:=(sublinear_sep_log_flux_translate h sr).2
    rw [hp] at eq
    exact (congrFun eq z).symm
  have vp(z:ℂ):V (z+shift)=V z:=by
    have same:(z+shift∈Ω) ↔ z∈Ω:=by change exp (z+shift)∈B ↔ exp z∈B;rw [expPer]
    by_cases hz:z∈Ω
    · simp only [V,indicator_of_mem hz,indicator_of_mem (same.mpr hz),a,congrFun hp z]
    · simp only [V,indicator_of_notMem hz,indicator_of_notMem (fun v=>hz (same.mp v))]
  have gp(z:ℂ):G (z+shift)=G z:=by
    have same:(z+shift∈Ω) ↔ z∈Ω:=by change exp (z+shift)∈B ↔ exp z∈B;rw [expPer]
    by_cases hz:z∈Ω
    · simp only [G,indicator_of_mem hz,indicator_of_mem (same.mpr hz),a,congrFun hp z,yp]
    · simp only [G,indicator_of_notMem hz,indicator_of_notMem (fun v=>hz (same.mp v))]
  have shiftEq(x θ:ℝ):(⟨x,θ⟩:ℂ)+shift=⟨x,θ+2*Real.pi⟩:=by apply Complex.ext <;> simp [shift]
  have initV(t:ℝ):V ⟨x₀,t⟩=0:=indicator_of_notMem (init t) _
  have up(x:ℝ)(hx:x₀≤x)(θ:ℝ):F ⟨x,θ⟩≤K^4*Real.exp x:=by
    let z:ℂ:=⟨x,θ⟩
    by_cases zin:z∈Ω
    · obtain ⟨height,rad⟩:=bounds z zin hx
      have dz:0≤a z:=le_max_right .. 
      let M:=K*Real.exp (x/4)
      have mp:0≤M:=mul_nonneg kp (Real.exp_pos _).le
      have amp:a z≤M:=max_le (by linarith only [cd,height,le_abs_self (h z-c)]) mp
      have lower:1≤ sublinearSepLogWeight h z:=graphAreaWeight_ge_one _ _
      have slope0:sublinearSepLogFluxX h z≤M:=by
        unfold sublinearSepLogFluxX
        apply (div_le_iff₀ (zero_lt_one.trans_le lower)).mpr
        calc fderiv ℝ h z 1≤M:=(le_abs_self _).trans rad
             _≤M*sublinearSepLogWeight h z:=le_mul_of_one_le_right mp lower
      have q:(a z)^3*sublinearSepLogFluxX h z≤M^3*M:=(mul_le_mul_of_nonneg_left slope0 (pow_nonneg dz 3)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dz amp 3) mp)
      have em:(Real.exp (x/4))^4=Real.exp x:=by rw [←Real.exp_nat_mul];congr 1;ring
      change F z≤_
      rw [show F z=(a z)^3*sublinearSepLogFluxX h z from indicator_of_mem zin _]
      calc _≤_:=q
           _=K^4*(Real.exp (x/4))^4:=by dsimp [M];ring
           _=_:=by rw [em]
    · change F z≤_
      rw [show F z=0 from indicator_of_notMem zin _];positivity
  have vanish:=a_squared_true_height_phase_with_a_zero_inner_circle_a_missing_point_on_each_circle_and_only_linear_physical_radial_flux_growth_cannot_have_any_positive_outer_mark V F G w start
    (fun z hz=>by obtain ⟨cw,_,_,sv,sf,sg,_⟩:=data z hz;exact ⟨sv,sf,sg,cw⟩)
    (fun z hz=>⟨(data z hz).2.1,(data z hz).2.2.1⟩)
    (fun z hz=>(data z hz).2.2.2.2.2.2.1)
    (fun z hz=>(data z hz).2.2.2.2.2.2.2.2.1)
    (fun x _=>by simpa only [shiftEq,zero_add] using gp (⟨x,0⟩:ℂ))
    (fun x _ θ=>by change V ⟨x,θ+2*Real.pi⟩=V ⟨x,θ⟩; rw [←shiftEq];exact vp _)
    (fun x hx=>by obtain ⟨θ,miss⟩:=cut x hx;exact ⟨θ,indicator_of_notMem miss _⟩) initV (fun x hx θ _=>up x hx θ)
  intro z zin large
  have v:V z≤0:=vanish z.re large z.im
  rw [show V z=(a z)^2 from indicator_of_mem zin _] at v
  have eq:a z=0:=by nlinarith only [v,sq_nonneg (a z)]
  exact sub_nonpos.mp ((le_max_left (h z-d) 0).trans_eq eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_physical_minimal_graph_phase_with_a_missing_point_on_each_circle_and_a_zero_inner_circle_does_not_rise_above_its_raised_floor_under_quarter_power_bounds
