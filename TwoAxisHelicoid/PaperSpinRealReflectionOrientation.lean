import TwoAxisHelicoid.PaperSpinRealModelReflection
import TwoAxisHelicoid.PaperSpinDiffeomorphismOrientation
import TwoAxisHelicoid.PaperSpinMarkedChartChain
import TwoAxisHelicoid.PaperSpinCoordinateCoefficientUnit
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Set Filter Complex Topology Manifold
open scoped Topology ComplexConjugate ContDiff Manifold SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)

/-- Complex conjugation reverses orientation at the point at infinity and thus
at every point of the real-branched compact model. -/
theorem realReflection_negative (p:B.Curve) :
    LinearMap.det (spinMarkDerivative (B.realReflection rs) p).toLinearMap<0 := by
  let d:=B.atInfinity
  let H:=B.realReflection rs
  have z:d B.infinity=0:=rfl
  have hz:(0:ℂ)∈d.target:=z ▸ d.map_source B.infinity_chart_domain
  have back:d.symm 0=B.infinity:=by rw [←z,d.left_inv B.infinity_chart_domain]
  have fix:H B.infinity=B.infinity:=rfl
  have hy:H (d.symm 0)∈d.source:=by rw [back,fix];exact B.infinity_chart_domain
  have cov:=spinMark_arbitrary_charts H d d B.infinityChart_maximal B.infinityChart_maximal 0 hz hy
    (H.contMDiff.mdifferentiable (by simp) _)
  let D:ℂ→L[ℂ]ℂ:=mfderiv Cp Cp d B.infinity
  let V:ℂ:=mfderiv Cp Cp d.symm (0:ℂ) (1:ℂ)
  let L:=spinMarkDerivative H B.infinity
  have u:=spin_chart_inverse_unit B.infinityChart_maximal hz
  change (show ℂ→L[ℂ]ℂ from mfderiv Cp Cp d (d.symm 0)) V=1 at u
  rw [back] at u
  have one:D 1*V=1:=(spinMark_line_scalar D V).symm.trans u
  rw [back,fix] at cov
  change spinMarkDz (fderiv ℝ (d ∘ H ∘ d.symm) 0)=D 1*spinMarkDz L*V at cov
  have germ:(d ∘ H ∘ d.symm)=ᶠ[𝓝 (0:ℂ)] conj:=B.infinity_coordinate_conjugation rs
  have dz:spinMarkDz (Complex.conjCLE : ℂ→L[ℝ]ℂ)=0:=
    (spinMark_coefficients (a:=0) (b:=1) (fun v=>by simp)).1
  have cc:fderiv ℝ (fun x:ℂ=>conj x) 0=(Complex.conjCLE : ℂ→L[ℝ]ℂ):=Complex.conjCLE.toContinuousLinearMap.fderiv
  rw [germ.fderiv_eq (𝕜:=ℝ),cc,dz] at cov
  have zero:spinMarkDz L=0:=by linear_combination (norm:=ring) -(cov) -spinMarkDz L*one
  have nonpos:LinearMap.det L.toLinearMap≤0:=by rw [spinMark_det,zero];simp
  rcases spinMark_orientation_constant H with pos|neg
  · exact False.elim ((not_lt_of_ge nonpos) (pos B.infinity))
  · exact neg p

variable {X:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [PreconnectedSpace X]

include rs in
/-- Every smooth marking onto the real branch model can be made positive
by an explicit self-diffeomorphism of its target. -/
theorem positive_marking_of_real_diffeomorphism (M:X ≃ₘ^∞⟮Rp,Rp⟯ B.Curve) :
    ∃ N:X ≃ₘ^∞⟮Rp,Rp⟯ B.Curve,∀ x,0<LinearMap.det (mfderiv Rp Rp N x).toLinearMap := by
  rcases spinMark_orientation_constant M with pos|neg
  · exact ⟨M,pos⟩
  let H:=B.realReflection rs
  refine ⟨M.trans H,?_⟩
  intro x
  have chain:=mfderiv_comp x (H.contMDiff.mdifferentiable (by simp) (M x)) (M.contMDiff.mdifferentiable (by simp) x)
  change 0<LinearMap.det (mfderiv Rp Rp ((H:B.Curve→B.Curve) ∘ M) x).toLinearMap
  rw [chain]
  change 0<LinearMap.det ((spinMarkDerivative H (M x)).toLinearMap.comp (spinMarkDerivative M x).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos_of_neg_of_neg (B.realReflection_negative rs (M x)) (neg x)

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.realReflection_negative
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.positive_marking_of_real_diffeomorphism
