import TwoAxisHelicoid.PaperSpinTangentSignedRescaling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_embedded_circle_same_range_tangent (u v:SpinEmbeddedCircle Y)
    (same:range u.curve.map=range v.curve.map) : u.curve.tangentClass=v.curve.tangentClass := by
  let a:=(u.curve.map.continuous.isClosedEmbedding u.injective).isEmbedding.toHomeomorph
  let b:=(v.curve.map.continuous.isClosedEmbedding v.injective).isEmbedding.toHomeomorph
  let k:=b.trans ((Homeomorph.setCongr same.symm).trans a.symm)
  let K:C(OrientationCircle,OrientationCircle):=⟨k,k.continuous⟩
  have hyp (q:OrientationCircle):u.curve.map (k q)=v.curve.map q := by
    let y:range u.curve.map:=(Homeomorph.setCongr same.symm) (b q)
    exact congrArg Subtype.val (a.apply_symm_apply y)
  obtain ⟨m,g,cg,lift,period⟩:=orientationCircle_degree_exists k.continuous
  have eq (t:ℝ):u.curve.map (g t:OrientationCircle)=v.curve.map (t:OrientationCircle) := (congrArg u.curve.map (lift t)).trans (hyp _)
  obtain ⟨sg,nz⟩:=spin_reparametrization_lift_smooth u v cg eq
  have cycle:Periodic (deriv g) 1 := by
    intro t
    have dz:=((sg.differentiable (by simp) (t+1)).hasDerivAt).comp t ((hasDerivAt_id' t).add_const 1)
    have dg:=((sg.differentiable (by simp) t).hasDerivAt).add_const (m:ℝ)
    have H:(g ∘ (fun x:ℝ=>x+1))=(fun x=>g x+m) := funext period
    have e:HasDerivAt (g ∘ (fun x:ℝ=>x+1)) (deriv g (t+1)) t := by simpa only [mul_one] using dz
    rw [H] at e
    exact e.unique dg
  let D:C(OrientationCircle,ℝ):=spinPeriodicCircleMap ⟨deriv g,sg.continuous_deriv (by simp)⟩ cycle
  have nonzero (q:OrientationCircle):D q≠0 := by obtain ⟨t,rfl⟩:=QuotientAddGroup.mk_surjective q;exact nz t
  let U:=spinEmbeddedCircleTangentMap u
  let V:=spinEmbeddedCircleTangentMap v
  have rel (q:OrientationCircle):V q=scaleNonzeroTangent (D q) (nonzero q) ((U.comp K) q) := by
    obtain ⟨t,rfl⟩:=QuotientAddGroup.mk_surjective q
    change V (t:OrientationCircle)=scaleNonzeroTangent (D (t:OrientationCircle)) _ (U (k (t:OrientationCircle)))
    rw [←lift t]
    apply Subtype.ext
    refine Bundle.TotalSpace.ext (eq t).symm ?_
    apply heq_of_eq
    let c:=chartAt ℂ (v.curve.map (t:OrientationCircle))
    have cs:v.curve.map (t:OrientationCircle)∈c.source := mem_chart_source ℂ _
    have cf:ContDiffAt ℝ ∞ (c ∘ circleRealParameter u.curve.map) (g t) :=
      ((smoothSurfaceChart_at _ ((eq t).symm ▸ cs)).comp (g t) (u.smooth (g t))).contDiffAt
    have idf:(c ∘ circleRealParameter u.curve.map) ∘ g=c ∘ circleRealParameter v.curve.map := funext (fun j=>congrArg c (eq j))
    have dv:=((cf.differentiableAt (by simp)).hasDerivAt.scomp t (sg.differentiable (by simp) t).hasDerivAt).deriv
    rw [idf] at dv
    change deriv (c ∘ circleRealParameter v.curve.map) t=((deriv g t:ℝ):ℂ) • deriv (chartAt ℂ (u.curve.map (g t:OrientationCircle)) ∘ circleRealParameter u.curve.map) (g t)
    rw [eq t]
    exact dv
  have final:=spin_nonzero_variable_tangent_scaling (U.comp K) V D nonzero rel
  rw [spin_circle_homology_reparam U k] at final
  exact (spin_embedded_circle_tangent_class u).symm.trans (final.symm.trans (spin_embedded_circle_tangent_class v))

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_embedded_value_of_same_range (u v:SpinEmbeddedCircle Y) (same:range u.curve.map=range v.curve.map) :
    u.curve.spinValue E μ sq=v.curve.spinValue E μ sq := by
  rw [u.curve.spin_eq_character E μ sq,v.curve.spin_eq_character E μ sq,spin_embedded_circle_same_range_tangent u v same]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_embedded_value_of_same_range
