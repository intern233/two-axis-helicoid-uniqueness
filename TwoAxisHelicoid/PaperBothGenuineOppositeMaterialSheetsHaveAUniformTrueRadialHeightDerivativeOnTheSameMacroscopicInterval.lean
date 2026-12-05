import TwoAxisHelicoid.PaperTheOppositelyOrientedOriginalSecondSheetHasAnArbitrarilySmallCartesianSlopeOnItsEntireCentralBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

theorem both_oppositely_oriented_material_radial_heights_have_small_derivatives_on_the_same_actual_interval
    {s:PaperSurface}{ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(turns:1≤n)(sp:0<σ)(small:102400*σ≤1)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {φ:ℝ}(direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi) :
    let H:=fun t:ℝ=>P.first.u ((Real.log t:ℂ)+(φ:ℂ)*I)
    let J:=fun t:ℝ=>P.secondHeight (t,φ)
    ∀r∈Icc (2*ℓ) (L/3), DifferentiableAt ℝ H r ∧ |deriv H r|≤σ ∧ DifferentiableAt ℝ J r ∧ |deriv J r|≤102400*σ := by
  intro H J r hr
  have rp:0<r:=by linarith only [hr.1,lp]
  have outer:3*r≤L:=by linarith only [hr.2]
  let w:=fun t:ℝ=>(Real.log t:ℂ)+(φ:ℂ)*I
  let dir:=Complex.exp ((φ:ℂ)*I)
  let z:ℂ:=(r:ℂ)*dir
  let u:=P.secondHeight ∘ centralMaterialPolarInverse φ
  obtain ⟨reg,_,bnd⟩:=the_whole_central_band_of_the_oppositely_oriented_actual_second_sheet_has_small_cartesian_slope normal ap lp turns sp small P hr.1 outer direction
  change ContDiffAt ℝ ∞ u z at reg
  have rad:HasDerivAt (fun t:ℝ=>(t:ℂ)*dir) dir r:=by
    have d:HasDerivAt ((↑):ℝ→ℂ) 1 r:=Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [one_mul] using d.mul_const dir
  have ju:= (reg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r rad
  have same:(u ∘ (fun t:ℝ=>(t:ℂ)*dir))=ᶠ[𝓝 r] J:=by
    filter_upwards [Ioi_mem_nhds rp] with t ht
    exact congrArg P.secondHeight (a_cartesian_disk_about_a_central_original_spiral_ray_has_a_quantified_continuous_polar_inverse φ ht).1
  have j':HasDerivAt J (fderiv ℝ u z dir) r:=ju.congr_of_eventuallyEq same.symm
  have nn:‖dir‖=1:=Complex.norm_exp_ofReal_mul_I φ
  have hJ:|deriv J r|≤102400*σ:=by rw [j'.deriv];simpa only [nn,mul_one] using bnd dir
  have nsub:((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
  have nt:=mul_le_mul_of_nonneg_left nsub (by positivity:0≤2*Real.pi)
  have win:w r∈almostFlatLogRegion (ℓ/4) L P.first.α n:=by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
    · exact Real.log_lt_log (by positivity) (by linarith only [hr.1,lp])
    · exact Real.log_lt_log rp (by linarith only [outer,rp])
    · linarith only [direction.1,Real.pi_pos]
    · linarith only [direction.2,nt,Real.pi_pos]
  have dw:HasDerivAt w ((r⁻¹:ℝ):ℂ) r:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (Real.hasDerivAt_log rp.ne')).add_const _
  have hu:= ((P.first.graph.smooth _ win).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r dw
  change HasDerivAt H (fderiv ℝ P.first.u (w r) ((r⁻¹:ℝ):ℂ)) r at hu
  have bound:=P.first.graph.gradient _ win
  have E:Real.exp (2*(w r).re)=r^2:=by
    simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    rw [two_mul,Real.exp_add,Real.exp_log rp,pow_two]
  rw [E] at bound
  have one:|fderiv ℝ P.first.u (w r) 1|≤σ*r:=by
    apply abs_le_of_sq_le_sq _ (mul_nonneg sp.le rp.le)
    nlinarith only [bound,sq_nonneg (fderiv ℝ P.first.u (w r) I)]
  refine ⟨hu.differentiableAt,?_,j'.differentiableAt,hJ⟩
  rw [hu.deriv,show ((r⁻¹:ℝ):ℂ)=r⁻¹ • (1:ℂ) by simp [Complex.real_smul],map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr rp)]
  have h:=mul_le_mul_of_nonneg_left one (inv_nonneg.mpr rp.le)
  calc _≤_:=h
       _=σ:=by field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_oppositely_oriented_material_radial_heights_have_small_derivatives_on_the_same_actual_interval
