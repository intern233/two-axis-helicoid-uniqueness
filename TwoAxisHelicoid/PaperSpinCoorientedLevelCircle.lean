import TwoAxisHelicoid.PaperSpinLevelTangentDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex SmoothPlanarSpin
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_quarter_turn_out_of_kernel {A:ℂ→L[ℝ]ℝ} (nz:A≠0) {v:ℂ} (vn:v≠0) (zero:A v=0) :
    A (I*v)≠0 := by
  intro z
  apply nz
  ext x
  let q:=x/v
  have rep:x=q.re • v + q.im • (I*v) := by
    rw [Complex.real_smul,Complex.real_smul,←mul_assoc,←add_mul,Complex.re_add_im]
    exact (div_mul_cancel₀ x vn).symm
  rw [rep,map_add,map_smul,map_smul,zero,z,smul_zero,smul_zero,add_zero]
  rfl

def spinLevelNormalEvaluation (f:Y→ℝ) (v:SurfaceNonzeroTangent Y):ℝ :=
  mfderiv Rplane 𝓘(ℝ) f v.val.1 (I • v.val.2)

theorem spin_level_normal_evaluation_continuous {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f):
    Continuous (spinLevelNormalEvaluation f) := by
  let c:SurfaceNonzeroTangent Y→SurfaceNonzeroTangent Y:=fun v=>spinComplexScaleTangent I I_ne_zero v
  have cc:Continuous c:=continuous_spinComplexScaleTangent _ continuous_const (fun _=>I_ne_zero) id continuous_id
  let look:=tangentBundleModelSpaceHomeomorph 𝓘(ℝ)
  exact continuous_snd.comp (look.continuous.comp ((sf.continuous_tangentMap (by simp)).comp
    (surfaceRealTangentHomeomorph.continuous.comp (continuous_subtype_val.comp cc))))

theorem spin_regular_level_circle_coorientation {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) (u:SpinEmbeddedCircle Y)
    {h:ℝ} (level:∀q,f (u.curve.map q)=h) (reg:∀q,spinSurfaceRegularAt f (u.curve.map q)) :
    (∀q,0<spinLevelNormalEvaluation f (spinEmbeddedCircleTangentMap u q)) ∨
    (∀q,spinLevelNormalEvaluation f (spinEmbeddedCircleTangentMap u q)<0) := by
  let g:=spinLevelNormalEvaluation f ∘ spinEmbeddedCircleTangentMap u
  have cg:Continuous g:=(spin_level_normal_evaluation_continuous sf).comp (spinEmbeddedCircleTangentMap u).continuous
  have nv (q:OrientationCircle):g q≠0 := by
    obtain ⟨t,rfl⟩:=QuotientAddGroup.mk_surjective q
    exact spin_quarter_turn_out_of_kernel (spin_regular_height_mfderiv_ne_zero sf (reg _)) (u.curve.regular t)
      (spin_constant_level_annihilates_velocity sf u level t)
  have m:=isPreconnected_univ.mapsTo_Ioi_or_Iio (b:=(0:ℝ)) cg.continuousOn (fun q _=>nv q)
  exact m.imp (fun pos q=>pos (mem_univ q)) (fun neg q=>neg (mem_univ q))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_regular_level_circle_coorientation
