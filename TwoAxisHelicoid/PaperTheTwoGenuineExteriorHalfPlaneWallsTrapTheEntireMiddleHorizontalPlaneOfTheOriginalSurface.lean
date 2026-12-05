import TwoAxisHelicoid.PaperEveryStrictlySignedLowTrueSemicircleExtendsToAStrictlySignedHalfPlaneWall
import TwoAxisHelicoid.PaperBothStrictInitialHeightBarriersExistOverTheSameTrueSemicircleAtEverySufficientlyLargeRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval
/-- Both true barriers exist over the very same exterior half plane, at all
radii above any sufficiently large chosen one. Their order is strict across
the full central plane, including the two unbounded rays. -/
theorem all_sufficiently_large_true_exterior_half_planes_have_positive_and_negative_material_walls_over_the_same_projection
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
      β 0=u ∧ β 1= -u ∧ (∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧      (∀q,Q (f q)= -Q q ∧ H (f q)=H q) ∧ (∀q,P (X (k q))=star (P (X q)) ∧ H (k q)= -H q) ∧
      ∃B:ℝ,0<B ∧ ∀r≥B,∃pos neg:C(unitInterval×Ici r,s.carrier),∀t:unitInterval,∀R:Ici r,
        Q (pos (t,R))=(R:ℝ) • β t ∧ Q (neg (t,R))=(R:ℝ) • β t ∧
        0<H (pos (t,R)) ∧ H (neg (t,R))<0 ∧ |H (pos (t,R))|≤(R:ℝ)/2 ∧ |H (neg (t,R))|≤(R:ℝ)/2 ∧
        inner ℝ m (N (pos (t,R)))≠0 ∧ inner ℝ m (N (neg (t,R)))≠0:=by
  intro X Q H
  obtain ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,ff,kk,D,dp,arcs⟩:=
    every_large_true_projected_circle_has_both_strict_initial_material_barriers_over_the_same_upper_semicircle
      s N nc unit orth horizontal vertical axis mu tilt
  have line0(a:ℝ):a • β 0∈s.image:=b0 ▸ line a
  have line1(a:ℝ):a • β 1∈s.image:=by rw [b1,smul_neg,←neg_smul];exact line (-a)
  obtain ⟨U,_,walls⟩:=every_strictly_positive_low_material_semicircle_extends_to_a_wholly_positive_exterior_half_plane_wall
    s N nc unit orth mu tilt P iso β geom line0 line1
  refine ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,ff,kk,max D U,dp.trans_le (le_max_left _ _),?_⟩
  intro r big
  have rd:D≤r:=(le_max_left _ _).trans big
  have ru:U≤r:=(le_max_right _ _).trans big
  have rp:0<r:=dp.trans_le rd
  obtain ⟨_,_,_,_,_,_,_,p,n,_,arc⟩:=arcs r rd
  obtain ⟨pos,_,posData⟩:=walls r ru p (innerSL ℝ m) (fun _=>rfl)
    (fun t=>⟨(arc t).1,(arc t).2.2.2.2.1,lt_trans (by linarith:0<r/8) (arc t).2.2.1⟩)
  have start(t:unitInterval):0<(-(innerSL ℝ m)) (X (n t)):=by
    change 0< -H (n t)
    have nn:= (arc t).2.2.2.1
    linarith
  obtain ⟨neg,_,negData⟩:=walls r ru n (-(innerSL ℝ m)) (fun v=>by change |-(inner ℝ m v)|=_;rw [abs_neg])
    (fun t=>⟨(arc t).2.1,(arc t).2.2.2.2.2.1,start t⟩)
  refine ⟨pos,neg,fun t R=>⟨(posData t R).1,(negData t R).1,(posData t R).2.2.2,?_,
    (posData t R).2.1,(negData t R).2.1,(posData t R).2.2.1,(negData t R).2.2.1⟩⟩
  exact neg_pos.mp (negData t R).2.2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_sufficiently_large_true_exterior_half_planes_have_positive_and_negative_material_walls_over_the_same_projection
