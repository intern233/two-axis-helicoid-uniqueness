import TwoAxisHelicoid.DiskCutLocusFreeArc
import TwoAxisHelicoid.PolarWeightedArea
import TwoAxisHelicoid.InjectiveLocalPartialChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Manifold Bundle Metric Filter MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The polar graph of a continuous radial function has zero planar
Lebesgue area, including when its length is infinite. -/
theorem continuous_polar_radial_graph_has_zero_plane_area (τ:ℝ→ℝ)(ct:Continuous τ):
    volume (range (fun θ:ℝ=>τ θ • diskCutFreeDir θ))=0:=by
  let A:Set (ℝ×ℝ):={u|u.1=τ u.2}
  have ma:MeasurableSet A:=(isClosed_eq continuous_fst (ct.comp continuous_snd)).measurableSet
  have az:(volume.prod volume) A=0:=by
    rw [Measure.prod_apply_symm ma]
    have slice(t:ℝ):(fun x:ℝ=>(x,t)) ⁻¹' A = ({τ t}:Set ℝ):=by ext x;rfl
    simp [slice]
  let S:Set ℂ:=measurableEquivRealProd ⁻¹' A
  have sz:volume S=0:=by
    rw [show volume S=(volume:Measure (ℝ×ℝ)) A from volume_preserving_equiv_real_prod.measure_preimage ma.nullMeasurableSet]
    exact az
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (polarCartesian_smooth.differentiable (by simp)).differentiableOn sz)
  rintro _ ⟨θ,rfl⟩
  let w:=polarParameterCLM (τ θ,θ)
  have hr:w.re=τ θ:=by simp [w,Complex.mul_re]
  have hi:w.im=θ:=by simp [w,Complex.mul_im]
  refine ⟨w,show w.re=τ w.im by rw [hi,hr],?_⟩
  change w.re • polarUnitDirection w.im=_
  rw [hr,hi];rfl

variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- The region of strictly minimizing exponential parameters in the principal
angular coordinate. -/
def minimizingSlitStar (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M)(R:ℝ):Set ℂ:=
  {z|z∈slitPlane ∧ ‖z‖<diskCutFreeCutTime g p R z.arg}

theorem the_exponential_map_is_a_single_injective_chart_on_its_minimizing_slit_star_and_omits_only_a_null_parameter_set
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R:ℝ}(pos:0<R)
    (cmp:IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal (2*R)})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0):
    let F:=framedExpMap g p
    let U:=minimizingSlitStar g p R
    let S: Set ℂ:={z|z∈ball (0:ℂ) R ∧ DiskCutFreeMinimizing g p z}
    IsOpen U ∧ U⊆S ∧ volume (S \ U)=0 ∧
      (∃Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞,(Φ:ℂ→M)=F ∧ Φ.source=U) ∧
      F '' S={q|riemannianEDistOf g p q<ENNReal.ofReal R}:=by
  intro F U S
  let τ:=diskCutFreeCutTime g p R
  have bigger:R<2*R:=by linarith
  have ct:Continuous τ:=disk_cut_free_cutTime_continuous g p cmp npc pos.le bigger
  have bound(θ:ℝ):τ θ≤R:=(disk_cut_free_cutTime_mem g p cmp pos.le bigger θ).1.2
  have op:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (isOpen_slitPlane.mem_nhds hz.1) (Filter.Tendsto.eventually_lt continuous_norm.continuousAt
      (ct.continuousAt.comp (continuousAt_arg hz.1)) hz.2)
  have param(z:ℂ):‖z‖ • diskCutFreeDir z.arg=z:=by rw [Complex.real_smul];exact Complex.norm_mul_exp_arg_mul_I z
  have sub:U⊆S:=by
    intro z hz
    have small:=hz.2.trans_le (bound z.arg)
    refine ⟨mem_ball_zero_iff.mpr small,?_⟩
    have mn:=disk_cut_free_cutTime_min g p cmp pos.le bigger z.arg ⟨norm_nonneg z,hz.2.le⟩
    rwa [param] at mn
  have inj:InjOn F U:=by
    intro z hz w hw same
    by_contra neq
    have ca:=sub hz
    have cb:=sub hw
    have positive:=norm_pos_iff.mpr (mem_slitPlane_iff_arg.mp hz.1).2
    have contradiction:=disk_cut_free_cutTime_eq_of_pair g p cmp npc pos.le bigger (θ:=z.arg)
      (t₀:=‖z‖) ⟨positive.le,(mem_ball_zero_iff.mp ca.1).le⟩ positive
      (ball_subset_ball bigger.le cb.1) (by rw [param];exact neq) (by rw [param];exact same) (by rw [param];exact ca.2) cb.2
    exact (ne_of_lt hz.2) contradiction.symm
  have loc:IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U:=fun z=>
    disk_cut_free_local_diffeo g p cmp npc ⟨z,ball_subset_ball bigger.le (sub z.property).1⟩
  let Φ:=injectiveLocalPartialChart ⟨U,op⟩ loc inj
  have nullLine:volume {z:ℂ|z.im=0}=0:=by
    let A:Set (ℝ×ℝ):=univ ×ˢ ({0}:Set ℝ)
    have ma:MeasurableSet A:=MeasurableSet.univ.prod (measurableSet_singleton _)
    have eq:{z:ℂ|z.im=0}=measurableEquivRealProd ⁻¹' A:=by ext z;simp [A]
    rw [eq,volume_preserving_equiv_real_prod.measure_preimage ma.nullMeasurableSet]
    change (volume.prod volume) (univ ×ˢ ({0}:Set ℝ))=0
    simp
  have missing:volume (S \ U)=0:=by
    apply measure_mono_null _ (measure_union_null nullLine (continuous_polar_radial_graph_has_zero_plane_area τ ct))
    intro z hz
    by_cases slit:z∈slitPlane
    · right
      have rle:‖z‖≤τ z.arg:=by
        by_contra! h
        have neg:=disk_cut_free_cutTime_not_min g p cmp pos.le bigger z.arg h (mem_ball_zero_iff.mp hz.1.1).le
        rw [param] at neg;exact neg hz.1.2
      have e:=le_antisymm rle (le_of_not_gt (fun h=>hz.2 ⟨slit,h⟩))
      exact ⟨z.arg,by change τ z.arg • diskCutFreeDir z.arg=z;rw [←e,param]⟩
    · left
      exact ((not_or.mp (fun h=>slit (Complex.mem_slitPlane_iff.mpr h))).2 |> not_not.mp)
  refine ⟨op,sub,missing,⟨Φ,rfl,rfl⟩,?_⟩
  ext q
  constructor
  · rintro ⟨z,⟨inside,mn⟩,rfl⟩
    change riemannianEDistOf g p (framedExpMap g p z)<ENNReal.ofReal R
    rw [mn]
    exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr (mem_ball_zero_iff.mp inside)
  · intro hq
    have large:=hq.trans_le (ENNReal.ofReal_le_ofReal bigger.le)
    obtain ⟨z,_,eqn,mn⟩:=disk_cut_free_exists_min g p cmp npc large
    have r:‖z‖<R:=by
      have distEq:=mn
      change riemannianEDistOf g p (framedExpMap g p z)=_ at distEq
      rw [eqn] at distEq
      exact (ENNReal.ofReal_lt_ofReal_iff pos).mp (distEq ▸ hq)
    exact ⟨z,⟨mem_ball_zero_iff.mpr r,mn⟩,eqn⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.continuous_polar_radial_graph_has_zero_plane_area
#print axioms TwoAxisHelicoid.the_exponential_map_is_a_single_injective_chart_on_its_minimizing_slit_star_and_omits_only_a_null_parameter_set



