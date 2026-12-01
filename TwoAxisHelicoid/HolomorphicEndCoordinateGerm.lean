import TwoAxisHelicoid.AntiholomorphicPunctureGerm

/-! Any two genuine holomorphic coordinates on the same punctured end
are related by a regular holomorphic germ at the added point. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000

theorem holomorphic_end_transition {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (E F : PuncturedComplexEnd M)
    (hE : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (hF : F.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) :
    ∃ k : ℂ → ℂ,AnalyticAt ℂ k 0 ∧ k 0=0 ∧
      (k =ᶠ[𝓝[≠] (0:ℂ)] F.coord ∘ E.coord.symm) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),k z∈F.coord.target ∧ F.coord.symm (k z)=E.coord.symm z) ∧
      Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
  classical
  let k : ℂ → ℂ:=fun z=>if z=0 then 0 else F.coord (E.coord.symm z)
  have zero : k 0=0 := by simp [k]
  have source : F.coord.source∈cocompact M := by
    simpa only [compl_compl] using F.compact_core.compl_mem_cocompact
  have target : E.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have germ : k =ᶠ[𝓝[≠] (0:ℂ)] F.coord ∘ E.coord.symm := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [k,show z≠0 from hz]
  have cont : ContinuousAt k 0 := by
    rw [continuousAt_iff_punctured_nhds,zero]
    exact (F.to_zero.comp E.from_zero).congr' germ.symm
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ),k z∈F.coord.target ∧ F.coord.symm (k z)=E.coord.symm z := by
    filter_upwards [germ,E.from_zero.eventually source] with z hz inside
    rw [hz]
    exact ⟨F.coord.map_source inside,F.coord.left_inv inside⟩
  have analytic : AnalyticAt ℂ k 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ cont
    filter_upwards [target,E.from_zero.eventually source,punctured_germ_eventually_local germ] with z hz inside eq
    exact ((complexAtlas_realized_transition hE hF ⟨hz,inside⟩).analyticAt.differentiableAt).congr_of_eventuallyEq eq
  refine ⟨k,analytic,zero,germ,data,?_⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,data.mono fun z hz=>?_⟩
  · simpa only [zero] using cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  · have h:=hz.1
    rw [F.target_eq] at h
    exact h.2

theorem holomorphic_end_coordinate_germ {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (E F : PuncturedComplexEnd M)
    (hE : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (hF : F.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) :
    ∃ k : ℂ → ℂ,AnalyticAt ℂ k 0 ∧ k 0=0 ∧ deriv k 0≠0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ),k z∈F.coord.target ∧ F.coord.symm (k z)=E.coord.symm z := by
  obtain ⟨k,ak,kz,ke,kdata,kt⟩ := holomorphic_end_transition E F hE hF
  obtain ⟨v,av,vz,ve,_,_⟩ := holomorphic_end_transition F E hF hE
  have target : E.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have eq : (v ∘ k) =ᶠ[𝓝[≠] (0:ℂ)] id := by
    filter_upwards [kt.eventually ve,kdata,target] with z hz h hzE
    change v (k z)=z
    rw [hz]
    change E.coord (F.coord.symm (k z))=z
    rw [h.2,E.coord.right_inv hzE]
  have full : (v ∘ k) =ᶠ[𝓝 (0:ℂ)] id := by
    have rest : ∀ᶠ z in 𝓝 (0:ℂ),z≠0 → v (k z)=z := by
      change ∀ᶠ z in 𝓝[≠] (0:ℂ),v (k z)=z at eq
      simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using eq
    filter_upwards [rest] with z hz
    by_cases h : z=0
    · simp [h,kz,vz]
    · exact hz h
  have one := (deriv_comp 0 (show DifferentiableAt ℂ v (k 0) by rw [kz];exact av.differentiableAt)
    ak.differentiableAt).symm.trans (full.deriv_eq.trans (deriv_id 0))
  exact ⟨k,ak,kz,fun h=>by simp [h] at one,kdata⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.holomorphic_end_coordinate_germ
