import TwoAxisHelicoid.PaperTheGenuineHolomorphicHeightDifferentialIsQuantitativelyControlledByPhysicalNormalTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A single, globally defined complex function on the actual material
end is holomorphic in its induced charts, has the true physical axial
height as real part, and has uniformly sublinear imaginary part. On
all transverse complex windows its holomorphic differential, divided
by the local physical chart scale, tends uniformly to zero. -/
theorem nonfillable_original_end_has_holomorphic_axial_height_with_sublinear_imaginary_part_and_transverse_derivative_decay
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):

    let X:=coordinateToEuclidean ∘ s.position
    ∃(m:E3)(K:Set s.carrier)(H:s.carrier→ℂ),(m=e1 ∨ m=e3) ∧ IsCompact K ∧
      (∀p,(H p).re=inner ℝ m (X p)) ∧
      (∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖→|(H p).im|<ε*‖X p‖) ∧
      ∃T:ChartedSpace ℂ s.carrier,letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧ (∀e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e) ∧
        (∀p∉K,AnalyticAt ℂ (H ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) ∧
        ∀C:ℝ,∀ε>0,∃r>0,∀p∉K,r≤‖X p‖→|(H p).re|≤C*(1+|(H p).im|)→
          let e:=chartAt ℂ p
          let D:=fderiv ℝ (X ∘ e.symm) (e p)
          ‖X p‖*(@surfaceCurvatureScale s.carrier s.topology s.charts s.position p)<ε ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε) ∧
            ‖deriv (H ∘ e.symm) (e p)‖≤ε*(‖D 1‖+‖D I‖):=by
  intro X
  obtain ⟨m,axis,_,win⟩:=all_transverse_complex_height_windows_of_the_nonfillable_surface_flatten s hs normal hS no horizontal vertical
  obtain ⟨K,Y,R,ck,rc,ru,ro,law,T,cm,charts,ha⟩:=
    s.original_end_has_one_physical_companion_and_simultaneously_holomorphic_heights
  obtain ⟨sub,flat⟩:=win K Y R ck rc ru ro law
  let H:=fun p:s.carrier=>((inner ℝ m (X p):ℝ):ℂ)+I*((inner ℝ m (coordinateToEuclidean (Y p)):ℝ):ℂ)
  have re(p:s.carrier):(H p).re=inner ℝ m (X p):=by simp [H]
  have im(p:s.carrier):(H p).im=inner ℝ m (coordinateToEuclidean (Y p)):=by simp [H]
  refine ⟨m,K,H,axis,ck,re,?_,T,cm,charts,ha m,?_⟩
  · simpa only [im] using sub
  · let _:=T
    let _:=cm
    intro C ε ep
    obtain ⟨r,rp,close⟩:=flat C ε ep
    refine ⟨r,rp,?_⟩
    intro p off large window e D
    rw [re,im,← real_inner_comm m (X p)] at window
    obtain ⟨curv,tilt⟩:=close p large window
    refine ⟨curv,tilt,?_⟩
    have source:p∈e.source:=mem_chart_source ℂ p
    have inv:e.symm (e p)=p:=e.left_inv source
    have g:=charts e (chart_mem_atlas ℂ p) (e p) (e.map_source source)
    have xd:DifferentiableAt ℝ (s.position ∘ e.symm) (e p):=(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (g.1 j)).differentiableAt
    have zd:DifferentiableAt ℝ (X ∘ e.symm) (e p):=coordinateToEuclidean.differentiableAt.comp (e p) xd
    have near:∀w:ℂ,(X ∘ e.symm) w∈M:=fun w=>hs ▸ mem_range_self (e.symm w)
    have analytic:AnalyticAt ℂ (H ∘ e.symm) (e p):=ha m p off
    apply physical_holomorphic_height_derivative_estimate_at_a_flattened_point (H:=H ∘ e.symm) (Z:=X ∘ e.symm) (z:=e p) (n:=N (X p)) analytic.differentiableAt zd (.of_forall fun w=>re (e.symm w)) _ tilt
    intro v
    have or:=normal.perpendicular _ _ _ zd.hasFDerivAt (.of_forall near) v
    simpa only [Function.comp_apply,inv] using or
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillable_original_end_has_holomorphic_axial_height_with_sublinear_imaginary_part_and_transverse_derivative_decay
