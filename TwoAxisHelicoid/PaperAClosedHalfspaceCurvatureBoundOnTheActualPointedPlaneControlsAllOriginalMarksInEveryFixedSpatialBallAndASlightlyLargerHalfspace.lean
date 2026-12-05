import TwoAxisHelicoid.PaperEveryActualCurvatureNormalizedPointedPlaneAtARemoteGrowingControlCoreHasUnboundedRadiusTimesItsOwnTruePrincipalCurvature
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A bound on a closed signed halfspace of the actual pointed plane gives
a uniform bound for all original material, in every fixed compact ball and
even in a small enlargement of the halfspace. -/
theorem a_closed_signed_halfspace_product_bound_on_an_actual_pointed_plane_controls_all_original_material_in_a_slightly_enlarged_halfspace_on_each_fixed_spatial_window
    {M:Type*}(o:M)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    {Z:ℕ→M→E3}{μ:ℕ→M→ℝ}{F:ℂ→E3}{k:ℂ→ℝ}
    (trace:range F=materialSetTrace l (fun i=>range (Z i)))
    (cv:∀(u:ℂ)(v:ℕ→M),Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F u)) →
       Tendsto (fun i=>μ i (v i)) (l:Filter ℕ) (𝓝 (k u)))
    {n:E3}{h C R ε:ℝ}(ep:0<ε)
    (bound:∀u:ℂ,‖F u‖≤R→h≤ inner ℝ (F u) n→(1+‖F u‖)*k u≤C):
    ∃η>0,∀ᶠ i in (l:Filter ℕ),∀w:M,‖Z i w‖≤R→h-η≤ inner ℝ (Z i w) n→
      (1+‖Z i w‖)*μ i w≤C+ε:=by
  classical
  by_contra none
  let r:=fun j:ℕ=>1/((j:ℝ)+1)
  let P:=fun j i=>∃w:M,‖Z i w‖≤R ∧ h-r j≤ inner ℝ (Z i w) n ∧ C+ε<(1+‖Z i w‖)*μ i w
  have bad(j:ℕ):∀ᶠ i in (l:Filter ℕ),P j i:=by
    rcases l.em (P j) with yes|no
    · exact yes
    exfalso
    apply none
    refine ⟨r j,by dsimp only [r];positivity,?_⟩
    filter_upwards [no] with i miss w small angle
    exact le_of_not_gt (fun viol=>miss ⟨w,small,angle,viol⟩)
  obtain ⟨j,jg,ok⟩:=diverging_diagonal_of_eventually_each finer P bad
  let v:=fun i=>if hx:P (j i) i then hx.choose else o
  have info:∀ᶠ i in (l:Filter ℕ),‖Z i (v i)‖≤R ∧ h-r (j i)≤ inner ℝ (Z i (v i)) n ∧ C+ε<(1+‖Z i (v i)‖)*μ i (v i):=
    ok.mono fun i hx=>by simpa only [v,dite_eq_left hx] using hx.choose_spec
  have within:∀ᶠ i in (l:Filter ℕ),Z i (v i)∈closedBall (0:E3) R:=info.mono fun _ hq=>mem_closedBall_zero_iff.mpr hq.1
  obtain ⟨x,xr,reach⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (l.map (fun i=>Z i (v i))) within
  have hit:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 x):=reach
  have mem:x∈materialSetTrace l (fun i=>range (Z i)):=materialSetTrace_contains_marked_limit (Eventually.of_forall fun i=>mem_range_self (v i)) hit
  obtain ⟨u,eq⟩:=trace.symm ▸ mem
  rw [←eq] at hit xr
  have loss:Tendsto (fun i=>h-r (j i)) (l:Filter ℕ) (𝓝 h):=by
    simpa only [r,Function.comp_apply,sub_zero] using (tendsto_const_nhds (x:=h)).sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp jg)
  have angle:Tendsto (fun i=>inner ℝ (Z i (v i)) n) (l:Filter ℕ) (𝓝 (inner ℝ (F u) n)):=hit.inner tendsto_const_nhds
  have high:=le_of_tendsto_of_tendsto loss angle (info.mono fun _ hh=>hh.2.1)
  have product:Tendsto (fun i=>(1+‖Z i (v i)‖)*μ i (v i)) (l:Filter ℕ) (𝓝 ((1+‖F u‖)*k u)):=(tendsto_const_nhds.add hit.norm).mul (cv u v hit)
  have viol:C+ε≤(1+‖F u‖)*k u:=le_of_tendsto_of_tendsto tendsto_const_nhds product (info.mono fun _ hh=>hh.2.2.le)
  linarith only [bound u (mem_closedBall_zero_iff.mp xr) high,viol,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_closed_signed_halfspace_product_bound_on_an_actual_pointed_plane_controls_all_original_material_in_a_slightly_enlarged_halfspace_on_each_fixed_spatial_window
