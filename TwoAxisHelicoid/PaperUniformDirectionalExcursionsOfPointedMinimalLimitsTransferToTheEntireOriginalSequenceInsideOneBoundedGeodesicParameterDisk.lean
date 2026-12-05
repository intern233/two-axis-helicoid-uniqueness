import TwoAxisHelicoid.PaperAProperNonflatActualPointedMinimalPlaneHitsEveryTranslatedPlaneAndDoesSoUniformlyInDirectionOnBoundedParameterDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Compactness of the ultrafilters finer than the sequential tail, in its elementary
diagonal form. An increasing family of physical windows which eventually suffices
at every ultrafilter already suffices eventually in one fixed window on the sequence. -/
theorem an_increasing_family_of_windows_eventually_sufficient_at_each_free_ultrafilter_is_sufficient_on_the_whole_sequence
    (P:ℕ→ℕ→Prop)(mono:∀i k K,k≤K→P i k→P i K)
    (all:∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃k:ℕ,∀ᶠ i in (l:Filter ℕ),P i k):
    ∃k:ℕ,∀ᶠ i in atTop,P i k:=by
  classical
  by_contra! no
  have fails(k:ℕ):∃i≥k,¬P i k:=by
    by_contra! yes
    exact (no k) (eventually_atTop.mpr ⟨k,fun i hi=>not_not_intro (yes i hi)⟩)
  choose f ge bad using fails
  have ft:Tendsto f atTop atTop:=tendsto_atTop_mono ge tendsto_id
  let l:=Ultrafilter.of (atTop:Filter ℕ)
  have finer:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  let u:=l.map f
  have uf:(u:Filter ℕ)≤atTop:=ft.mono_left finer
  obtain ⟨K,h⟩:=all u uf
  have pull:∀ᶠ k in (l:Filter ℕ),P (f k) K:=h
  obtain ⟨k,good,large⟩:=(pull.and ((eventually_ge_atTop K).filter_mono finer)).exists
  exact bad k (mono _ _ _ large good)

/-- Under locally uniform convergence, a true excursion in every direction on a bounded
parameter ball is transferred simultaneously in all directions to the original maps. -/
theorem simultaneous_original_excursions_from_a_whole_pointed_geodesic_plane
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)(base:F 0=0)
    (side:∀n:E3,‖n‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0<⟪F u,n⟫)
    {P:ℕ→ℂ→E3}(lim:TendstoLocallyUniformly P F (l:Filter ℕ))(H:ℝ):
    ∃k:ℕ,∀ᶠ i in (l:Filter ℕ),∀n:E3,‖n‖=1→∃u v:ℂ,‖u‖<(k:ℝ) ∧ ‖v‖<(k:ℝ) ∧
      ⟪P i u,n⟫ < -H ∧ H < ⟪P i v,n⟫:=by
  obtain ⟨K,_,all⟩:=(A.surjective_heights_and_uniform_directional_excursions proper base side).2 (H+1)
  obtain ⟨k,hk⟩:=exists_nat_gt K
  let D:=closedBall (0:ℂ) (k:ℝ)
  have uniform:=tendstoLocallyUniformly_iff_forall_isCompact.mp lim D (isCompact_closedBall _ _)
  refine ⟨k,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform 1 zero_lt_one] with i near
  intro n un
  have est(z:ℂ)(zk:‖z‖<K):|⟪P i z,n⟫-⟪F z,n⟫|<1:=by
    rw [←inner_sub_left]
    apply (abs_real_inner_le_norm _ _).trans_lt
    rw [un,mul_one,←dist_eq_norm,dist_comm]
    exact near z (mem_closedBall_zero_iff.mpr (zk.trans hk).le)
  obtain ⟨u,v,uk,vk,low,high⟩:=all n un
  refine ⟨u,v,uk.trans hk,vk.trans hk,?_,?_⟩
  · linarith [(abs_lt.mp (est u uk)).2]
  · linarith [(abs_lt.mp (est v vk)).1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_increasing_family_of_windows_eventually_sufficient_at_each_free_ultrafilter_is_sufficient_on_the_whole_sequence
#print axioms TwoAxisHelicoid.Paper.simultaneous_original_excursions_from_a_whole_pointed_geodesic_plane
