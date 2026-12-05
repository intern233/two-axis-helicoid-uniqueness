import TwoAxisHelicoid.PaperTheTrueIntrinsicRadialAndAngularCostsOfAnOriginalLogarithmicMaterialGraphOnlyRequireItsSmoothGraphIdentityAndItsPhysicalSlopeBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix Manifold
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
theorem the_true_intrinsic_radial_and_circular_costs_on_a_genuine_dilated_original_multigraph_are_linear_in_its_physical_radius_and_arc_length_divided_by_its_dilation
    {s:PaperSurface}{a:ℝ}(ap:0<a){U:Set ℂ}(op:IsOpen U){h:ℂ→ℝ}{φ:ℂ→s.carrier}{p:s.carrier}
    {E:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}(orth:∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (smooth:∀z∈U,ContDiffAt ℝ ∞ h z)(gradient:∀z∈U,fderiv ℝ h z 1 ^ 2+fderiv ℝ h z I ^ 2 ≤ Real.exp (2*z.re)/4)
    (graph:∀z∈U,E (a • s.position (φ z)-a • s.position p)=logarithmicGraph h z):
    (∀x y t:ℝ,x≤y→(∀v∈Icc x y,(⟨v,t⟩:ℂ)∈U)→
      riemannianEDistOf s.physicalInducedMetric (φ ⟨x,t⟩) (φ ⟨y,t⟩)≤ENNReal.ofReal (2*Real.exp 1*(Real.exp y-Real.exp x)/a)) ∧
    (∀x t u:ℝ,t≤u→(∀v∈Icc t u,(⟨x,v⟩:ℂ)∈U)→
      riemannianEDistOf s.physicalInducedMetric (φ ⟨x,t⟩) (φ ⟨x,u⟩)≤ENNReal.ofReal (2*Real.exp x*(u-t)/a)):=by
  let b:=Real.log a
  let ψ:=fun w:ℂ=>w+(b:ℂ)
  let Ω:=ψ ⁻¹' U
  let g:=fun w:ℂ=>a⁻¹*h (ψ w)
  have shift(w:ℂ):HasFDerivAt ψ (ContinuousLinearMap.id ℝ ℂ) w:=(hasFDerivAt_id w).add_const _
  have openΩ:IsOpen Ω:=op.preimage (continuous_id.add continuous_const)
  have gs(w:ℂ)(hw:w∈Ω):ContDiffAt ℝ ∞ g w:=contDiffAt_const.mul ((smooth _ hw).comp w (contDiffAt_id.add contDiffAt_const))
  have reb(w:ℂ):(ψ w).re=w.re+b:=rfl
  have expb:Real.exp b=a:=Real.exp_log ap
  have dd(w:ℂ)(hw:w∈Ω):HasFDerivAt g (a⁻¹ • fderiv ℝ h (ψ w)) w:=by
    have dx:=((smooth _ hw).differentiableAt (by simp)).hasFDerivAt.comp w (shift w)
    change HasFDerivAt (a⁻¹ • (h ∘ ψ)) (a⁻¹ • fderiv ℝ h (ψ w)) w
    simpa only [ContinuousLinearMap.comp_id] using dx.const_smul a⁻¹
  have gd(w:ℂ)(hw:w∈Ω):fderiv ℝ g w 1 ^ 2+fderiv ℝ g w I ^ 2 ≤ Real.exp (2*w.re)/4:=by
    rw [(dd w hw).fderiv]
    simp only [_root_.smul_apply,smul_eq_mul,mul_pow,←mul_add]
    have gr:=gradient _ hw
    rw [reb,show 2*(w.re+b)=2*w.re+(b+b) by ring,Real.exp_add,Real.exp_add,expb] at gr
    have mult:=mul_le_mul_of_nonneg_left gr (sq_nonneg a⁻¹)
    convert mult using 1
    field_simp
  have ph(w:ℂ)(hw:w∈Ω):E (s.position ((φ ∘ ψ) w)-s.position p)=logarithmicGraph g w:=by
    have eq:=graph _ hw
    rw [←smul_sub,map_smul] at eq
    have dx:Complex.exp (ψ w)=Complex.exp w*(a:ℂ):=by dsimp only [ψ];rw [Complex.exp_add,←Complex.ofReal_exp,expb]
    apply_fun fun z:Fin 3→ℝ=>a⁻¹ • z at eq
    rw [smul_smul,inv_mul_cancel₀ ap.ne',one_smul] at eq
    change E (s.position (φ (ψ w))-s.position p)=_
    rw [eq]
    ext j;fin_cases j <;> simp [logarithmicGraph,g,dx,Complex.mul_re,Complex.mul_im,ap.ne',mul_left_comm]
  obtain ⟨radial,circular⟩:=radial_and_circular_travel_on_an_original_logarithmic_material_graph_with_controlled_cartesian_slope_have_linear_true_intrinsic_cost openΩ gs gd orth ph
  have eval(x y:ℝ):ψ (⟨x-b,y⟩:ℂ)=⟨x,y⟩:=by apply Complex.ext <;> simp [ψ]
  have xval(x:ℝ):Real.exp (x-b)=Real.exp x/a:=by rw [Real.exp_sub,expb]
  constructor
  · intro x y t xy dom
    have range:∀v∈Icc (x-b) (y-b),(⟨v,t⟩:ℂ)∈Ω:=by
      intro v ⟨le,hi⟩
      change (⟨v,t⟩:ℂ)+(b:ℂ)∈U
      rw [show (⟨v,t⟩:ℂ)+(b:ℂ)=⟨v+b,t⟩ by apply Complex.ext <;> simp]
      exact dom (v+b) ⟨by linarith,by linarith⟩
    have h:=radial (x-b) (y-b) t (sub_le_sub_right xy b) range
    simp only [Function.comp_apply,eval,xval] at h
    convert h using 2;ring
  · intro x t u tu dom
    have range:∀v∈Icc t u,(⟨x-b,v⟩:ℂ)∈Ω:=by intro v hv;change ψ _∈U;rw [eval];exact dom _ hv
    have h:=circular (x-b) t u tu range
    simp only [Function.comp_apply,eval,xval] at h
    convert h using 2;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_intrinsic_radial_and_circular_costs_on_a_genuine_dilated_original_multigraph_are_linear_in_its_physical_radius_and_arc_length_divided_by_its_dilation
