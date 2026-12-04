import TwoAxisHelicoid.PaperSpinSaddleTangentSegments
import TwoAxisHelicoid.PaperSpinSaddleJetCycle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle Manifold SmoothPlanarSpin Complex
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_germ_mfderiv_equals_deriv {f:ℝ→Y} {t:ℝ} (hf:SmoothRegularSurfaceGerm f t):
    mfderiv 𝓘(ℝ) Rplane f t 1=deriv (chartAt ℂ (f t) ∘ f) t := by
  let y:=f t
  let L:ℝ→L[ℝ]ℂ:=(tangentSpaceCastModel Rplane y).toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℝ) Rplane f t).comp (tangentSpaceCastModel 𝓘(ℝ) t).symm.toContinuousLinearMap)
  have md:=hf.smooth.mdifferentiableAt (by simp)
  have fd:HasFDerivWithinAt (chartAt ℂ y ∘ f) L univ t := by
    simpa only [writtenInExtChartAt,extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,L,y,chartAt_self_eq,OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_apply,id_eq] using md.hasMFDerivAt.2
  exact (hasFDerivWithinAt_univ.mp fd).hasDerivAt.deriv.symm

theorem spin_genuine_jet_of_coordinate_arc (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {f:ℝ→Y} {B:ℝ→ℂ} {t:ℝ} (hf:SmoothRegularSurfaceGerm f t) (z:c.target) (v:PuncturedComplexSpinFiber)
    (pos:B t=z.val) (dv:HasDerivAt B v.val t) (same:f=ᶠ[𝓝 t] c.symm ∘ B) :
    smoothCurveGermTangent f t hf=spinCoordinateTangentInsertion c (z,v) := by
  let A:=spinCoordinateTangentLinear c z
  have tgt:B t∈c.target:=pos ▸ z.2
  have base:f t=c.symm z.val:=same.self_of_nhds.trans (congrArg c.symm pos)
  apply Subtype.ext
  refine Bundle.TotalSpace.ext base ?_
  apply heq_of_eq
  change deriv (chartAt ℂ (f t) ∘ f) t=A v.val
  rw [←spin_germ_mfderiv_equals_deriv hf]
  have dh:=(c.contMDiffOn_invFun _ tgt).contMDiffAt (c.open_target.mem_nhds tgt)
  have comp:=mfderiv_comp t (dh.mdifferentiableAt (by simp)) dv.differentiableAt.mdifferentiableAt
  have eq:(mfderiv 𝓘(ℝ) Rplane f t:ℝ→L[ℝ]ℂ) 1=(mfderiv 𝓘(ℝ) Rplane (c.symm ∘ B) t:ℝ→L[ℝ]ℂ) 1:=
    congrArg (fun L:ℝ→L[ℝ]ℂ=>L 1) same.mfderiv_eq
  have db:(mfderiv 𝓘(ℝ) Rplane B t:ℝ→L[ℝ]ℂ) 1=v.val:=by rw [mfderiv_eq_fderiv];exact dv.deriv
  have ev: (mfderiv 𝓘(ℝ) Rplane (c.symm ∘ B) t:ℝ→L[ℝ]ℂ) 1=(mfderiv Rplane Rplane c.symm (B t):ℂ→L[ℝ]ℂ) v.val :=
    (congrArg (fun L:ℝ→L[ℝ]ℂ=>L 1) comp).trans (congrArg (fun x:ℂ=>(mfderiv Rplane Rplane c.symm (B t) x:ℂ)) db)
  refine eq.trans (ev.trans ?_)
  rw [pos];rfl

theorem spin_saddle_inner_true_jet (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (disk:c.target=ball 0 R) (small:7*a<R) (i n:Bool) (t:ℝ) (ht:t∈Icc 0 (6*a))
    (z:c.target) (v:PuncturedComplexSpinFiber) (coord:(z.val,v.val)=
      (if n then -(spinSaddleAxisJet a e i (-(3*a)+t)) else spinSaddleAxisJet a e i (-(3*a)+t))) :
    (spinSaddleInnerSegment c ap ep ea disk small i n).tangentExtension t=spinCoordinateTangentInsertion c (z,v) :=by
  let S:=spinSaddleInnerSegment c ap ep ea disk small i n
  have len:S.duration=6*a:=rfl
  change S.tangentExtension t=_
  rw [S.tangent_on_interval _ (len ▸ ht)]
  let r (s:ℝ):= -(3*a)+s
  have d:HasDerivAt r 1 t:=(hasDerivAt_id t).const_add _
  let B (s:ℝ):=if n then -(spinSaddleAxisJet a e i (r s)).1 else (spinSaddleAxisJet a e i (r s)).1
  have dh:=((spin_saddle_axis_jet_derivative ap ep i (r t)).1.scomp t d)
  rw [one_smul] at dh
  have der:HasDerivAt B v.val t:=by
    have vc:=congrArg Prod.snd coord
    cases n
    · change v.val=(spinSaddleAxisJet a e i (r t)).2 at vc
      rw [vc];exact dh
    · change v.val= -(spinSaddleAxisJet a e i (r t)).2 at vc
      rw [vc];exact dh.neg
  refine spin_genuine_jet_of_coordinate_arc c _ z v ?_ der (Filter.EventuallyEq.rfl : S.path=ᶠ[𝓝 t] c.symm ∘ B)
  have x:=congrArg Prod.fst coord
  cases n <;> exact x.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_inner_true_jet
