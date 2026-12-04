import TwoAxisHelicoid.PaperSpinSaddleTangentCoordinates
import TwoAxisHelicoid.PaperSpinCoorientedLevelCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex SmoothPlanarSpin
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_coordinate_inverse_tangent (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (z:c.target) (v:ℂ) :
    mfderiv Rplane Rplane c (c.symm z.val) v=(spinCoordinateTangentLinear c z).symm v := by
  let A:=spinCoordinateTangentLinear c z
  let x:=A.symm v
  have left:c ∘ c.symm =ᶠ[𝓝 z.val] id:=
    Filter.Eventually.mono (c.open_target.mem_nhds z.property) (fun _ h=>c.right_inv h)
  have ds:=(c.contMDiffOn_invFun z.val z.property).contMDiffAt (c.open_target.mem_nhds z.property)
  have dc:=(c.contMDiffOn_toFun (c.symm z.val) (c.map_target z.property)).contMDiffAt (c.open_source.mem_nhds (c.map_target z.property))
  have comp:=mfderiv_comp z.val (dc.mdifferentiableAt (by simp)) (ds.mdifferentiableAt (by simp))
  rw [left.mfderiv_eq,mfderiv_id] at comp
  have it:mfderiv Rplane Rplane c (c.symm z.val) (A x)=x := (congrArg (fun L:ℂ→L[ℝ]ℂ=>L x) comp).symm
  let P:ℂ→ℂ:=mfderiv Rplane Rplane c (c.symm z.val)
  exact (congrArg P (A.apply_symm_apply v)).symm.trans it

def spinChartQuarterTurn (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (v:PuncturedComplexSpinFiber) (z:c.target):ℂ :=
  (spinCoordinateTangentLinear c z).symm (I • (spinCoordinateTangentLinear c z v.val))

theorem spin_continuous_chart_quarter_turn (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (v:PuncturedComplexSpinFiber) :
    Continuous (spinChartQuarterTurn c v) := by
  let F (z:c.target):SurfaceNonzeroTangent Y:=spinCoordinateTangentInsertion c (z,v)
  have cf:Continuous F := (spinCoordinateTangentInsertion c).continuous.comp (continuous_id.prodMk continuous_const)
  let J (z:c.target):SurfaceNonzeroTangent Y:=spinComplexScaleTangent I I_ne_zero (F z)
  have cj:Continuous J:=continuous_spinComplexScaleTangent _ continuous_const (fun _=>I_ne_zero) F cf
  let G (z:c.target):TangentBundle Rplane Y:=surfaceRealTangentHomeomorph (J z).val
  have cg:Continuous G:=surfaceRealTangentHomeomorph.continuous.comp (continuous_subtype_val.comp cj)
  let H:=tangentBundleModelSpaceHomeomorph Rplane
  apply continuous_iff_continuousAt.mpr
  intro z
  have dh:=(c.contMDiffOn_toFun (c.symm z.val) (c.map_target z.property)).contMDiffAt (c.open_source.mem_nhds (c.map_target z.property))
  have ct:ContinuousAt (tangentMap Rplane Rplane c) (G z):=dh.continuousAt_tangentMap (by simp)
  have cc:=continuous_snd.continuousAt.comp (H.continuous.continuousAt.comp (ct.comp cg.continuousAt))
  apply cc.congr
  filter_upwards with x
  exact spin_coordinate_inverse_tangent c x _

theorem spin_real_chart_has_fixed_orientation (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (v:PuncturedComplexSpinFiber)
    [PreconnectedSpace c.target] :
    (∀z,0<((spinChartQuarterTurn c v z)/v.val).im) ∨ (∀z,((spinChartQuarterTurn c v z)/v.val).im<0) := by
  let k (z:c.target):=spinChartQuarterTurn c v z/v.val
  have ck:Continuous k:=(spin_continuous_chart_quarter_turn c v).div_const v.val
  have nz (z:c.target):(k z).im≠0 := by
    intro bad
    let A:=spinCoordinateTangentLinear c z
    have vr:A v.val≠0:=fun h=>v.2 (A.injective (h.trans A.map_zero.symm))
    have real:((k z).re:ℂ)=k z:=by apply Complex.ext <;> simp [bad]
    have eq:spinChartQuarterTurn c v z=(k z).re • v.val:=by
      rw [Complex.real_smul,real]
      exact (div_mul_cancel₀ _ v.2).symm
    let w:ℂ:=A v.val
    have j:I*w=((k z).re:ℂ)*w:= by
      have w:=congrArg A eq
      change A (A.symm _) =_ at w
      rw [A.apply_symm_apply,map_smul] at w
      exact w
    have wn:w≠0:=vr
    have realI: I=((k z).re:ℂ):=(mul_left_inj' wn).mp j
    have contra:=congrArg Complex.im realI
    simp at contra
  have sides:=isPreconnected_univ.mapsTo_Ioi_or_Iio (b:=(0:ℝ)) (Complex.continuous_im.comp ck).continuousOn (fun z _=>nz z)
  exact sides.imp (fun h z=>h (mem_univ z)) (fun h z=>h (mem_univ z))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_real_chart_has_fixed_orientation
