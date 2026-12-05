import TwoAxisHelicoid.PaperEveryBoundedSpatialWindowInASingleSheetedPointedCurvatureZoomHasUniformUniqueNearestProjectionAndControlledSignedOriginalNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- Each sample approaching a point of the trace determines the same signed unit vector.
Uniform local spatial Lipschitz bounds pass to that field without changing ultrafilter. -/
theorem a_single_spatially_locally_lipschitz_signed_unit_field_describes_the_limits_of_all_material_samples_in_a_pointed_spatial_trace
    {I M:Type*}(l:Ultrafilter I)(Z:I→M→E3)(N:M→E3)(unit:∀v,‖N v‖=1)(S:Set E3)
    (present:∀x∈S,∃w:I→M,Tendsto (fun i=>Z i (w i)) (l:Filter I) (𝓝 x))
    (lips:∀T>0,∃δ>0,∀ᶠ i in (l:Filter I),∀p v:M,‖Z i p‖<T → dist (Z i v) (Z i p)<δ → ‖N v-N p‖≤8*dist (Z i v) (Z i p)):
    ∃ν:E3→E3,ContinuousOn ν S ∧ (∀x∈S,‖ν x‖=1) ∧
      (∀x∈S,∀w:I→M,Tendsto (fun i=>Z i (w i)) (l:Filter I) (𝓝 x) → Tendsto (N ∘ w) (l:Filter I) (𝓝 (ν x))) ∧
      ∀T>0,∃δ>0,∀x∈S,∀y∈S,‖x‖<T → dist y x<δ → dist (ν y) (ν x)≤8*dist y x:=by
  classical
  choose w converges using present
  have extract(x:E3)(hx:x∈S):∃n:E3,‖n‖=1 ∧ Tendsto (N ∘ w x hx) (l:Filter I) (𝓝 n):=by
    have one:sphere (0:E3) 1∈l.map (N ∘ w x hx):=by
      change ∀ᶠ i in (l:Filter I),N (w x hx i)∈sphere 0 1
      exact Eventually.of_forall (fun i=>mem_sphere_zero_iff_norm.mpr (unit _))
    obtain ⟨n,hn,lim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map (N ∘ w x hx)) one
    exact ⟨n,mem_sphere_zero_iff_norm.mp hn,lim⟩
  let ν:=fun x:E3=>if hx:x∈S then (extract x hx).choose else 0
  have un(x:E3)(hx:x∈S):‖ν x‖=1:=by simpa only [ν,dite_eq_left hx] using (extract x hx).choose_spec.1
  have base(x:E3)(hx:x∈S):Tendsto (N ∘ w x hx) (l:Filter I) (𝓝 (ν x)):=by simpa only [ν,dite_eq_left hx] using (extract x hx).choose_spec.2
  have bound(T:ℝ)(tp:0<T):∃δ>0,∀x∈S,∀y∈S,‖x‖<T → dist y x<δ → dist (ν y) (ν x)≤8*dist y x:=by
    obtain ⟨δ,dp,control⟩:=lips T tp
    refine ⟨δ,dp,?_⟩
    intro x hx y hy xt small
    have pair:=(converges y hy).dist (converges x hx)
    apply le_of_tendsto_of_tendsto ((base y hy).dist (base x hx)) (tendsto_const_nhds.mul pair)
    filter_upwards [control,(converges x hx).norm.eventually_lt_const xt,pair.eventually_lt_const small] with i close inside ds
    exact (dist_eq_norm _ _).trans_le (close _ _ inside ds)
  have continuous:ContinuousOn ν S:=by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε ep
    obtain ⟨δ,dp,bd⟩:=bound (‖x‖+1) (by positivity)
    refine ⟨min δ (ε/9),lt_min dp (by positivity),?_⟩
    intro y hy near
    have h:=bd x hx y hy (by linarith) (near.trans_le (min_le_left _ _))
    exact h.trans_lt (by linarith only [near.trans_le (min_le_right _ _),ep])
  refine ⟨ν,continuous,un,?_,bound⟩
  intro x hx p approach
  obtain ⟨δ,dp,control⟩:=lips (‖x‖+1) (by positivity)
  have pair:Tendsto (fun i=>dist (Z i (p i)) (Z i (w x hx i))) (l:Filter I) (𝓝 0):=by simpa only [dist_self] using approach.dist (converges x hx)
  have cap:Tendsto (fun i=>8*dist (Z i (p i)) (Z i (w x hx i))) (l:Filter I) (𝓝 0):=by simpa only [mul_zero] using pair.const_mul 8
  apply (base x hx).congr_dist
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ cap
  filter_upwards [control,(converges x hx).norm.eventually_lt_const (show ‖x‖<‖x‖+1 by linarith),pair.eventually_lt_const dp] with i close inside ds
  rw [dist_comm,dist_eq_norm]
  exact close _ _ inside ds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_spatially_locally_lipschitz_signed_unit_field_describes_the_limits_of_all_material_samples_in_a_pointed_spatial_trace
