import TwoAxisHelicoid.PaperGenuinePositiveAndNegativeInitialSemicirclesOverExactlyTheSameOriginalProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- The true two-axis surface has an entirely positive and an entirely
negative initial semicircle above *one and the same* standard planar
upper semicircle. Its two ends are the prescribed positive and negative
marked rays. All conclusions are uniform for every large physical radius. -/
theorem every_large_true_projected_circle_has_both_strict_initial_material_barriers_over_the_same_upper_semicircle
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun q=>fixedNormalProjection m (X q)
    let H:=fun q=>inner ℝ m (X q)
    ∃(u:E3)(P:E3→L[ℝ]ℂ)(β:C(unitInterval,E3))(f k:s.carrier≃ₜs.carrier),
      ((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧ (∀r:ℝ,r • u∈s.image) ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      β 0=u ∧ β 1= -u ∧ (∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧
      (∀q,Q (f q)= -Q q ∧ H (f q)=H q) ∧ (∀q,P (X (k q))=star (P (X q)) ∧ H (k q)= -H q) ∧
      ∃B>0,∀r≥B,∃o:s.carrier,X o=r • u ∧ ∃n:ℕ,∃g:Fin (n+1)→C(unitInterval,s.carrier),
        g 0 0=o ∧ (∀j:Fin n,g j.succ 0=f (g j.castSucc 1)) ∧
        (∀j t,Q (g j t)=r • β t ∧ |H (g j t)|≤r/2 ∧ inner ℝ m (N (g j t))≠0) ∧
        ∃gpos gneg:C(unitInterval,s.carrier),
          ((gpos=g (Fin.last n) ∧ ∀t,gneg t=f (k (g (Fin.last n) (unitInterval.symm t)))) ∨
           (gneg=g (Fin.last n) ∧ ∀t,gpos t=f (k (g (Fin.last n) (unitInterval.symm t))))) ∧
          ∀t,Q (gpos t)=r • β t ∧ Q (gneg t)=r • β t ∧ r/8<H (gpos t) ∧ H (gneg t)< -(r/8) ∧
            |H (gpos t)|≤r/2 ∧ |H (gneg t)|≤r/2 ∧ inner ℝ m (N (gpos t))≠0 ∧ inner ℝ m (N (gneg t))≠0:=by
  intro X Q H
  obtain ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,ff,kk,D,dp,chains⟩:=every_large_original_projected_circle_has_a_finite_material_chain_with_a_strict_signed_last_half_turn s N nc unit orth horizontal vertical axis mu tilt
  obtain ⟨U,_,trans⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  refine ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,ff,kk,max D U,dp.trans_le (le_max_left _ _),?_⟩
  intro r big
  have rd:D≤r:=(le_max_left _ _).trans big
  have ru:U≤r:=(le_max_right _ _).trans big
  have rp:=dp.trans_le rd
  obtain ⟨o,ho,n,g,g0,joins,all,signed⟩:=chains r rd
  refine ⟨o,ho,n,g,g0,joins,all,?_⟩
  apply an_actual_strict_initial_semicircle_yields_positive_and_negative_material_arcs_over_the_same_projection s N mu P ker β geom f k (g (Fin.last n)) ff kk (fun t=>⟨(all _ t).1,(all _ t).2.1⟩) _ signed
  intro q t proj h
  change Q q=r • β t at proj
  have length:‖Q q‖=r:=by rw [proj,norm_smul,(geom t).1,mul_one,Real.norm_eq_abs,abs_of_pos rp]
  exact trans r ru q (by change r/2≤‖Q q‖;rw [length];linarith) (by change ‖Q q‖≤2*r;rw [length];linarith) (by change |H q|≤_;change |H q|≤r/2 at h;linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_true_projected_circle_has_both_strict_initial_material_barriers_over_the_same_upper_semicircle

