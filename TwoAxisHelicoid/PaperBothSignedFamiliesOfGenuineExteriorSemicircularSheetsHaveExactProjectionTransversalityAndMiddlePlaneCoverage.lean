import TwoAxisHelicoid.PaperTheEntireDistantMiddlePlaneIsCoveredByFinitelyManyActualGlobalGraphsOnEachClosedHalfPlane
import TwoAxisHelicoid.PaperAFullClosedMaterialSemicircleSheetIsInjectiveFromItsExactTruePolarProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- Continuous finite signed families of material sheets simultaneously have
exact complex polar coordinates, global injectivity, transverse original
tangent planes, and exhaustive middle-plane fibers on both closed sides. -/
theorem the_two_finite_signed_families_of_exterior_material_sheets_are_injective_transverse_and_exhaust_every_middle_plane_fiber
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    let H:=fun p=>inner ℝ m (X p)
    ∃(u:E3)(P:E3→L[ℝ]ℂ)(β:C(unitInterval,E3)),
      ((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧ (∀r:ℝ,r • u∈s.image) ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      β 0=u ∧ β 1= -u ∧ (∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧
      ∃L:ℝ,0<L ∧ ∀B:ℝ,L≤B→∃(n:ℕ)(g:Bool→Fin n→C(unitInterval×Ici B,s.carrier)),
        (∀b i,Injective (g b i)) ∧ (∀(b:Bool)(i:Fin n)(t:unitInterval)(r:Ici B),
          Q (g b i (t,r))=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t) ∧
          (if b then -P else P) (X (g b i (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
          |H (g b i (t,r))|≤(r:ℝ)/2 ∧ inner ℝ m (N (g b i (t,r)))≠0) ∧
        ∀(b:Bool)(t:unitInterval)(r:Ici B)(p:s.carrier),H p=0→
          Q p=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t)→∃!i,g b i (t,r)=p:=by
  intro X Q H
  obtain ⟨u,P,β,f,tag,line,iso,ker,b0,b1,geom,ff,D,dp,cover⟩:=
    the_entire_true_middle_plane_is_exhausted_on_both_closed_exterior_half_planes_by_finitely_many_global_material_graphs
      s N nc unit orth horizontal vertical axis mu tilt
  obtain ⟨R,_,reg⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  refine ⟨u,P,β,tag,line,iso,ker,b0,b1,geom,max D R,dp.trans_le (le_max_left _ _),?_⟩
  intro B big
  have db:D≤B:=(le_max_left _ _).trans big
  have rb:R≤B:=(le_max_right _ _).trans big
  obtain ⟨n,F,wall,complete⟩:=cover B db
  let g(b:Bool)(i:Fin n):C(unitInterval×Ici B,s.carrier):=if b then (f: C(s.carrier,s.carrier)).comp (F i) else F i
  have pm:P m=0:=(ker m).2 ⟨1,one_smul ℝ _⟩
  have pq(p:s.carrier):P (Q p)=P (X p):=by
    change P (fixedNormalProjection m (X p))=_
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,pm,smul_zero,sub_zero]
  have pr(b:Bool)(i:Fin n)(t:unitInterval)(r:Ici B):Q (g b i (t,r))=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t) ∧ |H (g b i (t,r))|≤(r:ℝ)/2:=by
    cases b
    · exact ⟨(wall i t r).1,(wall i t r).2.1⟩
    · change Q (f (F i (t,r)))= -((r:ℝ) • β t) ∧ |H (f (F i (t,r)))|≤(r:ℝ)/2
      have z:Q (f (F i (t,r)))= -Q (F i (t,r)) ∧ H (f (F i (t,r)))=H (F i (t,r)):=ff _
      rw [z.2]
      exact ⟨z.1.trans (congrArg Neg.neg (wall i t r).1),(wall i t r).2.1⟩
  have complexProj(b:Bool)(i:Fin n)(t:unitInterval)(r:Ici B):
      (if b then -P else P) (X (g b i (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I):=by
    cases b
    · change P (X _)=_
      rw [←pq,(pr false i t r).1]
      simp only [Bool.false_eq_true,ite_false,map_smul,(geom t).2.2,Complex.real_smul]
    · change -(P (X _))=_
      rw [←pq,(pr true i t r).1]
      simp only [ite_true,map_neg,neg_neg,map_smul,(geom t).2.2,Complex.real_smul]
  refine ⟨n,g,fun b i=>the_exact_semicircular_polar_projection_makes_the_whole_closed_material_sheet_injective
    (fun p=>(if b then -P else P) (X p)) (dp.trans_le db) (g b i) (complexProj b i),?_,?_⟩
  · intro b i t r
    have rp:0<(r:ℝ):=dp.trans_le (db.trans r.2)
    have normq:‖Q (g b i (t,r))‖=(r:ℝ):=by
      rw [(pr b i t r).1]
      split <;> simp [norm_smul,(geom t).1,abs_of_pos rp]
    refine ⟨(pr b i t r).1,complexProj b i t r,(pr b i t r).2,reg r (rb.trans r.2) _ ?_ ?_ ?_⟩
    · change (r:ℝ)/2≤‖Q (g b i (t,r))‖
      rw [normq]
      exact half_le_self rp.le
    · change ‖Q (g b i (t,r))‖≤2*(r:ℝ)
      rw [normq]
      linarith
    · exact (pr b i t r).2.trans (half_le_self rp.le)
  · intro b t r p zero qp
    cases b
    · exact (complete t r p zero).1 qp
    · exact (complete t r p zero).2 (by change Q p= -((r:ℝ) • β t) at qp; simpa only [neg_smul] using qp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_finite_signed_families_of_exterior_material_sheets_are_injective_transverse_and_exhaust_every_middle_plane_fiber
