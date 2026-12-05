import TwoAxisHelicoid.PaperThePhysicalSeedOfEveryGenuineAngularSheetIsOneOfTheFourMarkedOriginalAxisRays
import TwoAxisHelicoid.PaperTheTrueHalfTurnProducesTheOppositePhysicalRaySheetOnTheSameLogarithmicWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- Both of the two marked transverse straight rays carry the actual
sheet, with the reference choice equal to the standard positive ray.
The second sheet is its genuine Schwarz image at precisely the same
physical radii and logarithmic arguments. -/
theorem both_standard_marked_transverse_axis_rays_carry_reflected_compatible_logarithmic_sheets
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    ∃(u:E3)(P:E3→L[ℝ]ℂ),((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧
      (∀r:ℝ,r • u∈s.image) ∧ P u=1 ∧ inner ℝ m u=0 ∧ (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧
      (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      ∃(f:s.carrier≃ₜs.carrier)(W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s N m u P A)
        (V:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s N m (-u) (-P) A),
        (∀q,coordinateToEuclidean (s.position (f q))=(2*inner ℝ m (coordinateToEuclidean (s.position q))) • m-coordinateToEuclidean (s.position q) ∧ inner ℝ m (N (f q))= -inner ℝ m (N q)) ∧
        (∀A,(V A).threshold=(W A).threshold) ∧
        (∀A,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(V A).threshold≤z.re ∧ |z.im|≤(A:ℝ),(V A).graph ⟨z,hb⟩=f ((W A).graph ⟨z,ha⟩)) ∧
        (∀A B,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(W B).threshold≤z.re ∧ |z.im|≤(B:ℝ),(W A).graph ⟨z,ha⟩=(W B).graph ⟨z,hb⟩) ∧
        (∀A B,∀z:ℂ,∀ha:(V A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(V B).threshold≤z.re ∧ |z.im|≤(B:ℝ),(V A).graph ⟨z,ha⟩=(V B).graph ⟨z,hb⟩):=by
  obtain ⟨u,P,ul,pu,hu,iso,ker,W,_⟩:=the_actual_transverse_axis_supports_one_compatible_embedded_sheet_on_all_centered_logarithmic_windows s N nc unit orth horizontal vertical axis mu tilt
  obtain ⟨f,ax⟩:=the_true_axial_half_turn_reflects_spatial_position_and_reverses_axial_normal s N nc unit orth horizontal vertical axis
  have pm:P m=0:=(ker m).mpr ⟨1,one_smul ℝ m⟩
  have h1(t:ℝ):t • e1∈s.image:=by
    obtain ⟨q,eq⟩:=horizontal t
    refine ⟨q,?_⟩
    change coordinateToEuclidean (s.position q)=_
    rw [eq]
    apply PiLp.ext;intro k;fin_cases k <;> simp [e1]
  have h3(t:ℝ):t • e3∈s.image:=by
    obtain ⟨q,eq⟩:=vertical t
    refine ⟨q,?_⟩
    change coordinateToEuclidean (s.position q)=_
    rw [eq]
    apply PiLp.ext;intro k;fin_cases k <;> simp [e3]
  let Cands:=fun (v:E3)(Q:E3→L[ℝ]ℂ)=>((m=e1 ∧ v=e3) ∨ (m=e3 ∧ v=e1)) ∧
    (∀r:ℝ,r • v∈s.image) ∧ Q v=1 ∧ inner ℝ m v=0 ∧ (∀k,‖fixedNormalProjection m k‖=‖Q k‖) ∧
    (∀k:E3,Q k=0 ↔ k∈range (fun t:ℝ=>t • m)) ∧ Nonempty ((A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s N m v Q A)
  have pos:∃v Q,Cands v Q:=by
    have tags:=the_real_seed_of_a_true_transverse_angular_chart_is_the_other_marked_coordinate_axis_up_to_sign (M:=s.image) ⟨s,rfl⟩ h1 h3 axis ul hu P pu iso
    have rawPos:((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∨ ((m=e1 ∧ -u=e3) ∨ (m=e3 ∧ -u=e1)):=by
      rcases tags with ⟨a,b|b⟩|⟨a,b|b⟩
      · exact Or.inl (Or.inl ⟨a,b⟩)
      · exact Or.inr (Or.inl ⟨a,by rw [b,neg_neg]⟩)
      · exact Or.inl (Or.inr ⟨a,b⟩)
      · exact Or.inr (Or.inr ⟨a,by rw [b,neg_neg]⟩)
    rcases rawPos with a|b
    · exact ⟨u,P,a,ul,pu,hu,iso,ker,⟨W⟩⟩
    · refine ⟨-u,-P,b,?_,?_,?_,?_,?_,⟨fun A=>(W A).oppositeRay f mu hu pm ax⟩⟩
      · intro r
        simpa only [smul_neg,neg_smul] using ul (-r)
      · simp [pu]
      · simp [hu]
      · intro v
        simpa using iso v
      · intro v
        simpa using ker v
  obtain ⟨v,Q,tag,vl,qv,hv,I,Ker,⟨Wc⟩⟩:=pos
  have qm:Q m=0:=(Ker m).mpr ⟨1,one_smul ℝ m⟩
  let V:=fun A=>(Wc A).oppositeRay f mu hv qm ax
  have nI(k:E3):‖fixedNormalProjection m k‖=‖(-Q) k‖:=by simpa using I k
  exact ⟨v,Q,tag,vl,qv,hv,I,Ker,f,Wc,V,ax,fun _=>rfl,fun _ _ _ _=>rfl,
    fun A B _ ha hb=>two_actual_centered_logarithmic_windows_agree_everywhere_on_their_common_domain s N nc unit orth mu Q I A.2.le B.2.le _ _ ha hb,
    fun A B _ ha hb=>two_actual_centered_logarithmic_windows_agree_everywhere_on_their_common_domain s N nc unit orth mu (-Q) nI A.2.le B.2.le _ _ ha hb⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_standard_marked_transverse_axis_rays_carry_reflected_compatible_logarithmic_sheets

