import TwoAxisHelicoid.PaperTheSquaredPositiveHeightOnARealLogarithmicMinimalGraphHasAnExplicitCubicFluxWhoseDivergenceIsExactlyThreeQuartersOfItsWeightedDirichletDensity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff
/-- An inner cutoff separated from the original phase wall supplies global
C¹ fields. No regularity of the zero-level boundary is needed. -/
theorem the_squared_height_above_a_raised_floor_on_one_real_open_logarithmic_minimal_graph_phase_and_its_cubic_flux_extend_by_zero_with_their_exact_weighted_dirichlet_identity
    {Ω U:Set ℂ}(op:IsOpen Ω)(h:ℂ→ℝ)(b:ℝ)
    (graph:∀z∈Ω,ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z)
    (wall:∀z∈U,z∉Ω → ∀ᶠ w in 𝓝 z,w∈Ω → h w≤b):
    let a:=fun z:ℂ=>max (h z-b) 0
    let V:=Ω.indicator (fun z=>(a z)^2)
    let F:=Ω.indicator (fun z=>(a z)^3*sublinearSepLogFluxX h z)
    let G:=Ω.indicator (fun z=>(a z)^3*sublinearSepLogFluxY h z)
    let k:=fun z:ℂ=>1+Ω.indicator (fun w=>(sublinearSepLogWeight h w)⁻¹-1) z
    ∀z∈U,ContDiffAt ℝ 1 V z ∧ ContDiffAt ℝ 1 F z ∧ ContDiffAt ℝ 1 G z ∧
      2*F z=k z*V z*fderiv ℝ V z 1 ∧ 2*G z=k z*V z*fderiv ℝ V z I ∧
      fderiv ℝ F z 1+fderiv ℝ G z I=(3/4)*k z*sublinearSepGradSq V z ∧
      (z∈Ω → ∀w:ℂ,fderiv ℝ V z w=2*a z*fderiv ℝ h z w) ∧
      (z∉Ω → fderiv ℝ V z=0):=by
  intro a V F G k z zu
  by_cases hz:z∈Ω
  · have t:=on_one_actual_logarithmic_minimal_graph_the_squared_cut_height_has_exact_weighted_energy_divergence_and_radial_flux h b (graph z hz).1 (graph z hz).2
    have v:V=ᶠ[𝓝 z] (fun p=>(a p)^2):=eventually_of_mem (op.mem_nhds hz) fun p hp=>indicator_of_mem hp _
    have f:F=ᶠ[𝓝 z] (fun p=>(a p)^3*sublinearSepLogFluxX h p):=eventually_of_mem (op.mem_nhds hz) fun p hp=>indicator_of_mem hp _
    have g:G=ᶠ[𝓝 z] (fun p=>(a p)^3*sublinearSepLogFluxY h p):=eventually_of_mem (op.mem_nhds hz) fun p hp=>indicator_of_mem hp _
    have ke:k z=(sublinearSepLogWeight h z)⁻¹:=by simp [k,hz]
    obtain ⟨sv,sf,sg,dv,fx,gy,law⟩:=t
    refine ⟨sv.congr_of_eventuallyEq v,sf.congr_of_eventuallyEq f,sg.congr_of_eventuallyEq g,?_,?_,?_,?_,fun no=>(no hz).elim⟩
    · rw [v.self_of_nhds,f.self_of_nhds,v.fderiv_eq,ke]
      simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using fx
    · rw [v.self_of_nhds,g.self_of_nhds,v.fderiv_eq,ke]
      simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using gy
    · rw [f.fderiv_eq,g.fderiv_eq,sublinearSepGradSq,v.fderiv_eq,ke]
      simpa only [sublinearSepGradSq,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using law
    · intro _ w;rw [v.fderiv_eq];exact dv w
  · have zero:∀ᶠ q in 𝓝 z,V q=0 ∧ F q=0 ∧ G q=0:=by
      filter_upwards [wall z zu hz] with q bound
      by_cases qh:q∈Ω
      · have vanish:a q=0:=max_eq_right (sub_nonpos.mpr (bound qh))
        simp [V,F,G,qh,vanish]
      · simp [V,F,G,qh]
    have v:V=ᶠ[𝓝 z] (fun _=>0):=zero.mono fun _ ok=>ok.1
    have f:F=ᶠ[𝓝 z] (fun _=>0):=zero.mono fun _ ok=>ok.2.1
    have g:G=ᶠ[𝓝 z] (fun _=>0):=zero.mono fun _ ok=>ok.2.2
    refine ⟨contDiffAt_const.congr_of_eventuallyEq v,contDiffAt_const.congr_of_eventuallyEq f,contDiffAt_const.congr_of_eventuallyEq g,?_,?_,?_,fun no=>(hz no).elim,?_⟩
    · rw [v.self_of_nhds,f.self_of_nhds];ring
    · rw [v.self_of_nhds,g.self_of_nhds];ring
    · simp [f.fderiv_eq,g.fderiv_eq,sublinearSepGradSq,v.fderiv_eq]
    · intro _;simp [v.fderiv_eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_squared_height_above_a_raised_floor_on_one_real_open_logarithmic_minimal_graph_phase_and_its_cubic_flux_extend_by_zero_with_their_exact_weighted_dirichlet_identity
