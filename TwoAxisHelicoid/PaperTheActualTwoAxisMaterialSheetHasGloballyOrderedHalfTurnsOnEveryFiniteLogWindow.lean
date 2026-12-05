import TwoAxisHelicoid.PaperAllRealHalfTurnsInTheCompatibleOriginalMaterialSheetHaveTheSameHeightChirality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
/-- The whole increasing-angle dependence, including the chirality of
the two sides of the real ray, comes from the original surface. -/
theorem the_actual_two_axis_original_sheet_has_the_same_strict_half_turn_order_across_every_signed_logarithmic_window
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    ∃(u:E3)(P:E3→L[ℝ]ℂ),(∀r:ℝ,r • u∈s.image) ∧ P u=1 ∧ inner ℝ m u=0 ∧ (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧
      (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      ∃W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s N m u P A,
        (∀A B,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(W B).threshold≤z.re ∧ |z.im|≤(B:ℝ),(W A).graph ⟨z,ha⟩=(W B).graph ⟨z,hb⟩) ∧
        let D:=fun A:{a:ℝ//0<a}=>{z:ℂ|(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ)}
        let H:=fun A (z:D A)=>inner ℝ m (coordinateToEuclidean (s.position ((W A).graph z)))
        (∀A:{a:ℝ//0<a},Real.pi≤(A:ℝ)→∀z v:D A,(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I→H A z<H A v) ∨
        (∀A:{a:ℝ//0<a},Real.pi≤(A:ℝ)→∀z v:D A,(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I→H A v<H A z):=by
  obtain ⟨u,P,ul,pu,hu,iso,ker,W,agree⟩:=the_actual_transverse_axis_supports_one_compatible_embedded_sheet_on_all_centered_logarithmic_windows s N nc unit orth horizontal vertical axis mu tilt
  obtain ⟨f,ax⟩:=the_actual_axial_half_turn_preserves_height_and_negates_transverse_coordinates s horizontal vertical axis P ((ker m).mpr ⟨1,one_smul ℝ m⟩)
  exact ⟨u,P,ul,pu,hu,iso,ker,W,agree,one_chirality_controls_every_half_turn_on_all_compatible_two_sided_original_logarithmic_windows s N nc unit orth mu P iso ker hu f ax W agree⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_two_axis_original_sheet_has_the_same_strict_half_turn_order_across_every_signed_logarithmic_window

