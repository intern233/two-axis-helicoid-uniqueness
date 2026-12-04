import TwoAxisHelicoid.PaperSpinUnparametrizedMulticurve
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space Y] in
theorem spin_smooth_lift_of_regular_arc (u:SpinEmbeddedCircle Y) {g:ℝ→ℝ} {γ:ℝ→Y} {t:ℝ}
    (cg:ContinuousAt g t) (germ:SmoothRegularSurfaceGerm γ t)
    (eq:(circleRealParameter u.curve.map) ∘ g =ᶠ[𝓝 t] γ) : ContDiffAt ℝ ∞ g t ∧ deriv g t≠0 := by
  let c:=chartAt ℂ (γ t)
  let U:=c ∘ circleRealParameter u.curve.map
  let G:=c ∘ γ
  have src:γ t∈c.source := mem_chart_source ℂ _
  have equal:u.curve.map (g t:OrientationCircle)=γ t:=eq.self_of_nhds
  have su:ContDiffAt ℝ ∞ U (g t) := ((smoothSurfaceChart_at _ (equal.symm ▸ src)).comp (g t) (u.smooth (g t))).contDiffAt
  have sg:ContDiffAt ℝ ∞ G t := ((smoothSurfaceChart_at _ src).comp t germ.smooth).contDiffAt
  have nz:deriv U (g t)≠0 := by
    have hr:=u.curve.regular (g t)
    change deriv (chartAt ℂ (u.curve.map (g t:OrientationCircle)) ∘ circleRealParameter u.curve.map) (g t)≠0 at hr
    rwa [equal] at hr
  have germEq:U ∘ g =ᶠ[𝓝 t] G := eq.mono (fun x hx=>congrArg c hx)
  have smooth:=spin_parameter_smooth_of_regular_image cg su sg nz germEq
  refine ⟨smooth,?_⟩
  intro z
  have d:=((su.differentiableAt (by simp)).hasDerivAt.scomp t (smooth.differentiableAt (by simp)).hasDerivAt).deriv
  rw [germEq.deriv_eq,z,zero_smul] at d
  exact germ.regular d

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_real_lift_of_embedded_arc (u:SpinEmbeddedCircle Y) {γ:ℝ→Y} {a b:ℝ} (ab:a<b)
    (cg:ContinuousOn γ (Icc a b)) (inj:InjOn γ (Icc a b)) (inc:γ '' Icc a b⊆range u.curve.map) :
    ∃g:ℝ→ℝ,Continuous g ∧ (∀t∈Icc a b,u.curve.map (g t:OrientationCircle)=γ t) ∧
      (StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b)) ∧ |g b-g a|<1 := by
  let k (x:ℝ):=max a (min b x)
  have kc:Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have bounds (x:ℝ):k x∈Icc a b := ⟨le_max_left ..,max_le ab.le (min_le_left ..)⟩
  have eqk {x:ℝ} (hx:x∈Icc a b):k x=x := by simp [k,min_eq_right hx.2,max_eq_right hx.1]
  let v:C(ℝ,range u.curve.map):=⟨fun x=>⟨γ (k x),inc ⟨k x,bounds x,rfl⟩⟩,(cg.comp_continuous kc bounds).subtype_mk _⟩
  let e:=(u.curve.map.continuous.isClosedEmbedding u.injective).isEmbedding.toHomeomorph
  let ψ:C(ℝ,OrientationCircle):=⟨e.symm ∘ v,e.symm.continuous.comp v.continuous⟩
  obtain ⟨b₀,hb₀⟩:=(QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples (1:ℝ))) (ψ 0)
  obtain ⟨g,⟨_,hg⟩,_⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts ψ 0 b₀ hb₀
  have hit (t:ℝ) (ht:t∈Icc a b):u.curve.map (g t:OrientationCircle)=γ t := by
    have eq:(g t:OrientationCircle)=e.symm (v t):=congrFun hg t
    rw [eq]
    exact (congrArg Subtype.val (e.apply_symm_apply (v t))).trans (congrArg γ (eqk ht))
  have inject : InjOn g (Icc a b):=fun x hx y hy h=>inj hx hy ((hit x hx).symm.trans ((congrArg (fun z:ℝ=>u.curve.map (z:OrientationCircle)) h).trans (hit y hy)))
  have only {x y:ℝ} (hx:x∈Icc a b) (hy:y∈Icc a b) (e:(g x:OrientationCircle)=(g y:OrientationCircle)):x=y :=
    inj hx hy ((hit x hx).symm.trans ((congrArg u.curve.map e).trans (hit y hy)))
  refine ⟨g,g.continuous,hit,g.continuous.continuousOn.strictMonoOn_of_injOn_Icc' ab.le inject,abs_lt.mpr ⟨?_,?_⟩⟩
  · by_contra! bad
    obtain ⟨x,hx,h⟩:=intermediate_value_Icc' ab.le g.continuous.continuousOn (show g a-1∈Icc (g b) (g a) from ⟨by linarith,by linarith⟩)
    have kx:=only hx (left_mem_Icc.mpr ab.le) (by rw [h,AddCircle.coe_sub];simp)
    rw [kx] at h;linarith
  · by_contra! bad
    obtain ⟨x,hx,h⟩:=intermediate_value_Icc ab.le g.continuous.continuousOn (show g a+1∈Icc (g a) (g b) from ⟨by linarith,by linarith⟩)
    have kx:=only hx (left_mem_Icc.mpr ab.le) (by rw [h,AddCircle.coe_add];simp)
    rw [kx] at h;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_real_lift_of_embedded_arc
#print axioms TwoAxisHelicoid.Paper.spin_smooth_lift_of_regular_arc
