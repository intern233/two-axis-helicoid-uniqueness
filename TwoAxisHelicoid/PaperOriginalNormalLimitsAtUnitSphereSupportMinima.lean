import TwoAxisHelicoid.PaperOriginalPatchNormalLimitAtEveryParameter
import TwoAxisHelicoid.PaperPhysicalSquaredRadiusHessian
import TwoAxisHelicoid.PaperActualFirstConnectingSphereHasRadialHighCurvatureMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- Every actual plaque sample at a unit-sphere relative support minimum
has one of the two radial limiting normals on the original ultrafilter. -/
theorem ActualRegularLimitPatch.its_original_normal_at_a_unit_support_minimum_is_radial
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    (ap:∀i,0<a i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {z:ℂ}(zin:z∈ball 0 (1/4096:ℝ)):
    let F:=coordinateToEuclidean ∘ Q.position
    ‖F z‖=1→IsLocalMinOn (fun w:E3=>‖w‖^2) L (F z)→
    ∃n:E3,(n=F z ∨ n= -F z) ∧ Tendsto (fun i=>N (coordinateToEuclidean (s.position (Q.parameter i z)))) (l:Filter ℕ) (𝓝 n):=by
  intro F unit m
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨n,un,lim⟩:=norm_one_field_ultrafilter_limit l (fun i=>N (X (Q.parameter i z))) (fun i=>normal.unit _ (mem_range_self _))
  have ci:ContinuousAt F z:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic z zin).continuousAt
  have ts:Tendsto F (𝓝 z) (𝓝[L] (F z)):=tendsto_nhdsWithin_iff.mpr
    ⟨ci.tendsto,Filter.mem_of_superset (isOpen_ball.mem_nhds zin) (fun w hw=>Q.in_limit w hw)⟩
  have minimum:IsLocalMin (fun w=>‖F w‖^2) z:=ts.eventually m
  let T:=coordinateToEuclidean.comp (fderiv ℝ Q.position z)
  have inj:Injective T:=surfaceCartesianEquiv.symm.injective.comp (Q.regular z zin)
  have actual(v:ℂ):inner ℝ (T v) n=0:=(actual_patch_normal_limit_at_every_parameter ap Q normal zin un lim _).mp ⟨v,rfl⟩
  have radial(v:ℂ):inner ℝ (T v) (F z)=0:=by
    have df:=physical_squared_radius_first_derivative (Q.analytic z zin).differentiableAt (0:E3) v
    simp only [sub_zero] at df
    change fderiv ℝ (fun w=>‖F w‖^2) z v=2*inner ℝ (F z) (T v) at df
    rw [minimum.fderiv_eq_zero] at df
    rw [real_inner_comm]
    linarith only [show 0=2*inner ℝ (F z) (T v) from df]
  exact ⟨n,regular_plane_unit_normal_choices inj unit un radial actual,lim⟩

/-- On a short unit-sphere chord, changing endpoint orientations never
shortens the unoriented normal distance below the chord itself. -/
theorem short_unit_sphere_chord_le_signed_distance {u v n m:E3}(unit:‖u‖=1)(short:dist v u≤1)
    (su:n=u ∨ n= -u)(sv:m=v ∨ m= -v):dist v u≤dist m n:=by
  have big:‖v-u‖≤‖v+u‖:=by
    have tri:=norm_sub_le (v+u) (v-u)
    have id:(v+u)-(v-u)=(2:ℝ) • u:=by rw [two_smul];abel
    rw [id,norm_smul,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ)),unit,mul_one] at tri
    rw [dist_eq_norm] at short
    linarith
  rcases su with rfl|rfl <;> rcases sv with rfl|rfl
  · rfl
  · simpa only [dist_eq_norm,neg_sub,add_comm,sub_eq_add_neg,←neg_add, norm_neg] using big
  · simpa only [dist_eq_norm,sub_neg_eq_add] using big
  · simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.its_original_normal_at_a_unit_support_minimum_is_radial
#print axioms TwoAxisHelicoid.Paper.short_unit_sphere_chord_le_signed_distance
