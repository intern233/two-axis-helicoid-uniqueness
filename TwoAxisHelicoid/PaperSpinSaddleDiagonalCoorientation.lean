import TwoAxisHelicoid.PaperSpinRealChartOrientation
import TwoAxisHelicoid.PaperSpinLocalizedRegularLevels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex SmoothPlanarSpin Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinSaddleDiagonalDirection:PuncturedComplexSpinFiber := ⟨1+I,by intro h;have w:=congrArg Complex.re h;simp at w⟩

theorem spin_saddle_diagonal_normal_evaluation (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (z:c.target) {r h s:ℝ} (re:z.val.re=r) (im:z.val.im=r) (f:Y→ℝ) (sf:ContMDiffAt Rplane 𝓘(ℝ) ∞ f (c.symm z.val))
    (model:f ∘ c.symm =ᶠ[𝓝 z.val] (fun w=>h+s*(w.re^2-w.im^2))) :
    spinLevelNormalEvaluation f (spinCoordinateTangentInsertion c (z,spinSaddleDiagonalDirection))=
        (-4*s*r)*((spinChartQuarterTurn c spinSaddleDiagonalDirection z)/spinSaddleDiagonalDirection.val).im := by
  let v:=spinSaddleDiagonalDirection
  let A:=spinCoordinateTangentLinear c z
  let J:=spinChartQuarterTurn c v z
  let k:=J/v.val
  have jrep:J=k*v.val:=(div_mul_cancel₀ _ v.2).symm
  have scal:J.re-J.im= -2*k.im:=by
    conv_lhs => rw [jrep]
    change (k*(1+I)).re-(k*(1+I)).im=_
    simp [mul_add];ring
  let D:ℂ→L[ℝ]ℝ:=mfderiv Rplane 𝓘(ℝ) f (c.symm z.val)
  have dh:=(c.contMDiffOn_invFun z.val z.property).contMDiffAt (c.open_target.mem_nhds z.property)
  have comp:=mfderiv_comp z.val (sf.mdifferentiableAt (by simp)) (dh.mdifferentiableAt (by simp))
  change mfderiv Rplane 𝓘(ℝ) (f ∘ c.symm) z.val=D.comp (mfderiv Rplane Rplane c.symm z.val) at comp
  rw [mfderiv_eq_fderiv] at comp
  have eq:D (A J)= fderiv ℝ (fun w:ℂ=>h+s*(w.re^2-w.im^2)) z.val J :=by
    rw [←model.fderiv_eq]
    exact (congrArg (fun L:ℂ→L[ℝ]ℝ=>L J) comp).symm
  have dq := (((Complex.reCLM.hasFDerivAt (x:=z.val)).mul (Complex.reCLM.hasFDerivAt (x:=z.val))).sub
    ((Complex.imCLM.hasFDerivAt (x:=z.val)).mul (Complex.imCLM.hasFDerivAt (x:=z.val)))).const_mul s
  have dp:=dq.const_add h
  have qeq:(fun w:ℂ=>h+s*(w.re^2-w.im^2))=fun w:ℂ=>h+s*((w.re*w.re)-(w.im*w.im)):=by ext w;simp [pow_two]
  change HasFDerivAt (fun w:ℂ=>h+s*((w.re*w.re)-(w.im*w.im))) _ z.val at dp
  rw [qeq,dp.fderiv] at eq
  have out:D (A J)=s*(2*r*J.re-2*r*J.im):=by
    convert eq using 1
    simp [re,im];left;ring
  change D (I • (A v.val))=(-4*s*r)*k.im
  have JA:A J= I • (A v.val):=A.apply_symm_apply _
  rw [←JA,out]
  linear_combination (2*s*r:ℝ)*scal

theorem spin_saddle_diagonal_matching_signs (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) [PreconnectedSpace c.target]
    (z₁ z₂:c.target) {r h s:ℝ} (rp:0<r) (sn:s≠0)
    (x₁:z₁.val.re=r) (y₁:z₁.val.im=r) (x₂:z₂.val.re= -r) (y₂:z₂.val.im= -r)
    (f:Y→ℝ) (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (m₁:f ∘ c.symm =ᶠ[𝓝 z₁.val] (fun w=>h+s*(w.re^2-w.im^2)))
    (m₂:f ∘ c.symm =ᶠ[𝓝 z₂.val] (fun w=>h+s*(w.re^2-w.im^2))) :
    0<spinLevelNormalEvaluation f (spinCoordinateTangentInsertion c (z₁,spinSaddleDiagonalDirection))*
        (-spinLevelNormalEvaluation f (spinCoordinateTangentInsertion c (z₂,spinSaddleDiagonalDirection))) := by
  rw [spin_saddle_diagonal_normal_evaluation c z₁ x₁ y₁ f sf.contMDiffAt m₁,
    spin_saddle_diagonal_normal_evaluation c z₂ x₂ y₂ f sf.contMDiffAt m₂]
  let β (z:c.target):=((spinChartQuarterTurn c spinSaddleDiagonalDirection z)/spinSaddleDiagonalDirection.val).im
  have prod:0<β z₁*β z₂:=by
    rcases spin_real_chart_has_fixed_orientation c spinSaddleDiagonalDirection with pos|neg
    · exact mul_pos (pos _) (pos _)
    · exact mul_pos_of_neg_of_neg (neg _) (neg _)
  have p:=mul_pos (sq_pos_of_ne_zero (mul_ne_zero sn rp.ne')) prod
  change 0<(-4*s*r*β z₁)* -(-4*s*(-r)*β z₂)
  nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_diagonal_matching_signs
