import TwoAxisHelicoid.PaperOneEmbeddedOriginalMaterialSheetCrossesTheTrueAxisOnEveryCenteredLogarithmicHalfStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- A single connected two-sided angular lift in the actual material
surface, expressed in the logarithm of its physical projection. -/
structure TrueCenteredAxialLogarithmicWindow (s:PaperSurface)(N:s.carrier→E3)(m u:E3)(P:E3→L[ℝ]ℂ)(A:ℝ) where
  threshold:ℝ
  graph:C({z:ℂ|threshold≤z.re ∧ |z.im|≤A},s.carrier)
  injective:Injective graph
  projection:∀z:{x:ℂ|threshold≤x.re ∧ |x.im|≤A},P (coordinateToEuclidean (s.position (graph z)))=Complex.exp z
  seed:∀z:{x:ℂ|threshold≤x.re ∧ |x.im|≤A},(z:ℂ).im=0→coordinateToEuclidean (s.position (graph z))=Real.exp (z:ℂ).re • u
  transverse:∀z:{x:ℂ|threshold≤x.re ∧ |x.im|≤A},inner ℝ m (N (graph z))≠0
  sublinear:∀ε>0,∃R:ℝ,∀z:{x:ℂ|threshold≤x.re ∧ |x.im|≤A},R≤Real.exp (z:ℂ).re→|inner ℝ m (coordinateToEuclidean (s.position (graph z)))|≤ε*Real.exp (z:ℂ).re
  halfTurn:∀z:{x:ℂ|threshold≤x.re ∧ |x.im|≤A},(z:ℂ).im≠0→(Complex.exp (((z:ℂ).im:ℂ)*Complex.I)).im=0→inner ℝ m (coordinateToEuclidean (s.position (graph z)))≠0

/-- Uniqueness on the full overlap of any two two-sided log windows. -/
theorem two_actual_centered_logarithmic_windows_agree_everywhere_on_their_common_domain
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m u:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    {A B:ℝ}(ap:0≤A)(bp:0≤B)(g:TrueCenteredAxialLogarithmicWindow s N m u P A)(f:TrueCenteredAxialLogarithmicWindow s N m u P B)
    {z:ℂ}(zg:g.threshold≤z.re ∧ |z.im|≤A)(zf:f.threshold≤z.re ∧ |z.im|≤B):
    g.graph ⟨z,zg⟩=f.graph ⟨z,zf⟩:=by
  let L:=max g.threshold f.threshold
  let a:=min A B
  let D:Set ℂ:={x|L≤x.re ∧ |x.im|≤a}
  let _:PreconnectedSpace D:=isPreconnected_iff_preconnectedSpace.mp (the_centered_logarithmic_half_strip_is_path_connected L a (le_min ap bp)).isConnected.isPreconnected
  let hg:D→{x:ℂ|g.threshold≤x.re ∧ |x.im|≤A}:=fun x=>⟨x,(le_max_left _ _).trans x.2.1,x.2.2.trans (min_le_left _ _)⟩
  let hf:D→{x:ℂ|f.threshold≤x.re ∧ |x.im|≤B}:=fun x=>⟨x,(le_max_right _ _).trans x.2.1,x.2.2.trans (min_le_right _ _)⟩
  let G:C(D,s.carrier):=⟨g.graph ∘ hg,g.graph.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let F:C(D,s.carrier):=⟨f.graph ∘ hf,f.graph.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let o:D:=⟨(L:ℂ),by change L≤L ∧ |(0:ℝ)|≤a;rw [abs_zero];exact ⟨le_rfl,le_min ap bp⟩⟩
  have base:G o=F o:=by
    apply (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding).injective
    exact (g.seed (hg o) rfl).trans (f.seed (hf o) rfl).symm
  have proj(x:D):fixedNormalProjection m (coordinateToEuclidean (s.position (G x)))=fixedNormalProjection m (coordinateToEuclidean (s.position (F x))):=by
    apply sub_eq_zero.mp
    rw [←map_sub,←norm_eq_zero,iso,map_sub]
    change ‖P (coordinateToEuclidean (s.position (g.graph (hg x))))-P (coordinateToEuclidean (s.position (f.graph (hf x))))‖=0
    rw [g.projection,f.projection]
    exact norm_eq_zero.mpr (sub_self _)
  exact a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu G F (fun x=>g.transverse (hg x)) proj o base ⟨z,max_le zg.1 zf.1,le_min zg.2 zf.2⟩

/-- The physical surface, the two axes and the far-normal estimate
produce one compatible family on every finite-width log half strip. -/
theorem the_actual_transverse_axis_supports_one_compatible_embedded_sheet_on_all_centered_logarithmic_windows
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    ∃(u:E3)(P:E3→L[ℝ]ℂ),(∀r:ℝ,r • u∈s.image) ∧ P u=1 ∧ inner ℝ m u=0 ∧ (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧
      (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      ∃W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s N m u P A,
        ∀A B,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(W B).threshold≤z.re ∧ |z.im|≤(B:ℝ),(W A).graph ⟨z,ha⟩=(W B).graph ⟨z,hb⟩:=by
  obtain ⟨u,P,ul,pu,hmu,iso,ker,W,_,_⟩:=all_real_angular_windows_of_the_true_transverse_ray_form_one_compatible_sheet_with_strict_half_turn_order s N nc unit orth horizontal vertical axis mu tilt
  have line(t:ℝ):t • m∈s.image:=by
    rcases axis with rfl|rfl
    · obtain ⟨q,eq⟩:=horizontal t
      refine ⟨q,?_⟩
      change coordinateToEuclidean (s.position q)=_
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e1]
    · obtain ⟨q,eq⟩:=vertical t
      refine ⟨q,?_⟩
      change coordinateToEuclidean (s.position q)=_
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e3]
  have existsWindow(A:{a:ℝ//0<a}):Nonempty (TrueCenteredAxialLogarithmicWindow s N m u P A):=by
    obtain ⟨L,G,ig,gp,g0,reg,sm,nozero⟩:=one_embedded_original_material_sheet_on_every_centered_logarithmic_half_strip s N (norm_ne_zero_iff.mp (mu.trans_ne one_ne_zero)) line P ker A.2 (W ⟨-A,neg_ne_zero.mpr A.2.ne'⟩) (W ⟨A,A.2.ne'⟩)
    exact ⟨⟨L,G,ig,gp,g0,reg,sm,nozero⟩⟩
  let V:=fun A=>Classical.choice (existsWindow A)
  exact ⟨u,P,ul,pu,hmu,iso,ker,V,fun A B _ ha hb=>two_actual_centered_logarithmic_windows_agree_everywhere_on_their_common_domain s N nc unit orth mu P iso A.2.le B.2.le _ _ ha hb⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_centered_logarithmic_windows_agree_everywhere_on_their_common_domain
#print axioms TwoAxisHelicoid.Paper.the_actual_transverse_axis_supports_one_compatible_embedded_sheet_on_all_centered_logarithmic_windows

