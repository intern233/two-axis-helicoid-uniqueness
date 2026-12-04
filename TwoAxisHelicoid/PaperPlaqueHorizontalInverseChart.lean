import TwoAxisHelicoid.PaperCentralPlaqueProjectionBounds
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.InverseFunction
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open DifferentialGeometry
open Set Function Filter Topology Metric Complex Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace Manifold
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {b:E3} {r:ℝ}
universe u

/-- Small gap differential on all physical unit tangents gives a genuine
smooth inverse horizontal chart and a physical bound for its differential. -/
theorem RawSingularCenteredGraph.tangent_control_gives_horizontal_inverse
    (P:RawSingularCenteredGraph A b r) (rp:0<r) :
    ∃ ε C:ℝ,0<ε ∧ 0<C ∧ ∀ {M:Type u} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (X:M→E3) (_sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (q:M),
    Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q) →
    (∀ v:TangentSpace 𝓘(ℝ,ℂ) q,let w:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q v
       ‖w‖=1 → |fderiv ℝ P.heightGap b w|<ε) →
    IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (P.basePoint ∘ X) q ∧
    ∀ v:TangentSpace 𝓘(ℝ,ℂ) q,‖mvfderiv 𝓘(ℝ,ℂ) X q v‖≤C*‖mvfderiv 𝓘(ℝ,ℂ) (P.basePoint ∘ X) q v‖ := by
  obtain ⟨K,kp,normb⟩:=P.horizontal_gap_coordinates_control_ambient_norm rp
  refine ⟨1/(2*K),2*K,by positivity,by positivity,?_⟩
  intro M _ _ _ X sx q inj small
  let U:=P.basePoint ∘ X
  let projH:=P.horizontalProjection
  let D:=fderiv ℝ P.heightGap b
  let T:=mvfderiv 𝓘(ℝ,ℂ) X q
  have bprojH:HasFDerivAt P.basePoint projH (X q):=by
    convert projH.hasFDerivAt.comp (X q) ((hasFDerivAt_id (X q)).sub_const b) using 1
    all_goals rfl
  have proj:mvfderiv 𝓘(ℝ,ℂ) U q=projH.comp T:=by
    have ch:=mvfderiv_comp q (g:=P.basePoint) (f:=X) (contMDiffAt_iff_contDiffAt.mpr (show ContDiffAt ℝ ∞ P.basePoint (X q) from projH.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)) |>.mdifferentiableAt (by simp)) ((sx q).mdifferentiableAt (by simp))
    rw [mvfderiv_eq_fderiv,bprojH.fderiv] at ch
    exact ch
  have raw(v:TangentSpace 𝓘(ℝ,ℂ) q):‖T v‖≤2*K*‖projH (T v)‖:=by
    by_cases zero:T v=0
    · simp [zero]
    have pos:0<‖T v‖:=norm_pos_iff.mpr zero
    let c:=‖T v‖⁻¹
    have cp:0<c:=inv_pos.mpr pos
    let w:=c • T v
    have wn:‖w‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp,inv_mul_cancel₀ pos.ne']
    have sw:T (c • v)=w:=T.map_smul c v
    have h:=small (c • v)
    change ‖(T (c • v):E3)‖=1 → |D (T (c • v))|<_ at h
    rw [sw] at h
    have nd:=normb w
    rw [wn] at nd
    change 1≤K*(‖projH w‖+|D w|) at nd
    have less:=mul_lt_mul_of_pos_left (h wn) kp
    have half:K*(1/(2*K))=1/2:=by field_simp
    rw [half] at less
    have bnd:1≤2*K*‖projH w‖:=by linarith
    change 1≤2*K*‖projH (c • T v)‖ at bnd
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos cp] at bnd
    have zz:=mul_le_mul_of_nonneg_left bnd pos.le
    dsimp only [c] at zz
    field_simp [pos.ne'] at zz
    linarith
  have bound(v:TangentSpace 𝓘(ℝ,ℂ) q):‖T v‖≤2*K*‖mvfderiv 𝓘(ℝ,ℂ) U q v‖:=by rw [proj];exact raw v
  refine ⟨?_,bound⟩
  have one:Injective (mvfderiv 𝓘(ℝ,ℂ) U q):=by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have sm:=bound v
    rw [hv,norm_zero,mul_zero,norm_le_zero_iff] at sm
    exact inj (sm.trans T.map_zero.symm)
  let B:ℂ→L[ℝ]ℂ:=mvfderiv 𝓘(ℝ,ℂ) U q
  let E:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective B.toLinearMap ⟨one,LinearMap.injective_iff_surjective.mp one⟩).toContinuousLinearEquiv
  have smoothU:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ U:=(show ContDiff ℝ ∞ P.basePoint from projH.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp sx
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv U smoothU q E ((smoothU q).mdifferentiableAt (by simp)).hasMFDerivAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.tangent_control_gives_horizontal_inverse
