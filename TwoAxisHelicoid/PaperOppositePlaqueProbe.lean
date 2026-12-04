import TwoAxisHelicoid.PaperUniformPlaqueSideExclusion
import TwoAxisHelicoid.PaperPhysicalPlaqueOrientation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem continuous_nonvanishing_connected_endpoints {T:Type*} [TopologicalSpace T] {K:Set T}
    (conn:IsPreconnected K) (f:T→ℝ) (cf:ContinuousOn f K) (nz:∀ t∈K,f t≠0) {x y:T}
    (hx:x∈K) (hy:y∈K):0<f x*f y:=by
  have impossible {a b:T} (ha:a∈K) (hb:b∈K) (lo:f a≤0) (hi:0≤f b):False:=by
    obtain ⟨w,hw,eq⟩:=conn.intermediate_value ha hb cf (show (0:ℝ)∈Icc (f a) (f b) from ⟨lo,hi⟩)
    exact nz w hw eq
  rcases (nz x hx).lt_or_gt with a|a <;> rcases (nz y hy).lt_or_gt with b|b
  · exact mul_pos_of_neg_of_neg a b
  · exact False.elim (impossible hx hy a.le b.le)
  · exact False.elim (impossible hy hx b.le a.le)
  · exact mul_pos a b

/-- An arbitrarily close point on the opposite normal ray lies on the
same strict side of every sufficiently broad nearby plaque as the
central singular point. The choice of this point works for all plaques. -/
theorem raw_opposite_point_on_fixed_side_of_all_plaques
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R d:ℝ} (rp:0<R) (dp:0<d) (Q:RawSingularCenteredGraph A o R) {σ:ℝ} (sg:σ=1 ∨ σ= -1) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ U∈𝓝 o,∃ y∈U,σ*Q.heightGap y<0 ∧
      ∀ b∈ball o ρ,∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A b r,0<σ*Q.heightGap b →
      ball o ρ⊆P.basePoint ⁻¹' ball (0:ℂ) r ∧ 0<P.heightGap o*P.heightGap y := by
  obtain ⟨ρ,pr,barriers⟩:=raw_uniform_plaque_excludes_opposite_closed_side finer A regular rp dp Q
  refine ⟨ρ,pr,?_⟩
  intro U nh
  let Y:=fun t:ℝ=>physicalPlaquePoint Q.frame Q.height o (-σ*t,0)
  have Y0:Y 0=o:=by
    change physicalPlaquePoint Q.frame Q.height o (-σ*0,0)=o
    rw [mul_zero]
    exact physicalPlaquePoint_origin Q.frame Q.zero_height o
  have cy:Continuous Y:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt ((physicalPlaquePoint Q.frame Q.height o) ∘ (fun t:ℝ=>(-σ*t,(0:ℂ)))) t
    apply ContinuousAt.comp
    · exact physicalPlaquePoint_continuousAt Q.frame o (-σ*t,0) (Q.graphData 0 (mem_ball_self rp)).1.continuousAt
    · fun_prop
  have val(t:ℝ):Q.heightGap (Y t)= -σ*t:=congrArg Prod.fst (physicalPlaquePoint_coordinates Q.frame Q.height o (-σ*t,0))
  obtain ⟨δ,δp,near⟩:=Metric.mem_nhds_iff.mp ((Y0 ▸ cy.continuousAt.tendsto : Tendsto Y (𝓝 0) (𝓝 o)).eventually
    (show ∀ᶠ y in 𝓝 o,y∈U∩ball o ρ from inter_mem nh (ball_mem_nhds _ pr)))
  have good (t:ℝ) (ht:t∈Icc 0 (δ/2)):Y t∈U∩ball o ρ:=near (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith [ht.2]))
  have left:(0:ℝ)∈Icc 0 (δ/2):=left_mem_Icc.mpr (half_pos δp).le
  have right:δ/2∈Icc 0 (δ/2):=right_mem_Icc.mpr (half_pos δp).le
  have signed(t:ℝ):σ*Q.heightGap (Y t)= -t:=by rw [val];rcases sg with rfl|rfl <;>ring
  refine ⟨Y (δ/2),(good _ right).1,by rw [signed];linarith,?_⟩
  intro b hb r dr P pos
  obtain ⟨chart,side⟩:=barriers b hb r dr P
  let F:=P.heightGap ∘ Y
  have cf:ContinuousOn F (Icc 0 (δ/2)):=P.heightGap_continuousOn.comp cy.continuousOn
    (fun t ht=>chart (good t ht).2)
  have nz(t:ℝ) (ht:t∈Icc 0 (δ/2)):F t≠0:=side σ sg pos _ (good t ht).2 (by rw [signed];linarith [ht.1])
  have same:=continuous_nonvanishing_connected_endpoints isPreconnected_Icc F cf nz left right
  change 0<P.heightGap (Y 0)*P.heightGap (Y (δ/2)) at same
  exact ⟨chart,Y0 ▸ same⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_opposite_point_on_fixed_side_of_all_plaques
