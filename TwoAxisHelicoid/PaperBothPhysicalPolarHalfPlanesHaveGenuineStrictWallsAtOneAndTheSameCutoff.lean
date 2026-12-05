import TwoAxisHelicoid.PaperTheTwoGenuineExteriorHalfPlaneWallsTrapTheEntireMiddleHorizontalPlaneOfTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval
/-- In both polar half planes the true central plane is strictly enclosed.
The base radius is common to both sides and can subsequently be increased
past any independent compact core. -/
theorem both_signed_physical_half_planes_have_genuine_positive_and_negative_material_walls_at_every_sufficiently_large_radius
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
      ∃B:ℝ,0<B ∧ ∀r≥B,∀b:Bool,∃pos neg:C(unitInterval×Ici r,s.carrier),∀t:unitInterval,∀R:Ici r,
        let w:=(R:ℝ) • β t
        Q (pos (t,R))=(if b then -w else w) ∧ Q (neg (t,R))=(if b then -w else w) ∧
        0<H (pos (t,R)) ∧ H (neg (t,R))<0 ∧ |H (pos (t,R))|≤(R:ℝ)/2 ∧ |H (neg (t,R))|≤(R:ℝ)/2 ∧
        inner ℝ m (N (pos (t,R)))≠0 ∧ inner ℝ m (N (neg (t,R)))≠0:=by
  intro X Q H
  obtain ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,fl,flip,D,dp,make⟩:=
    all_sufficiently_large_true_exterior_half_planes_have_positive_and_negative_material_walls_over_the_same_projection
      s N nc unit orth horizontal vertical axis mu tilt
  obtain ⟨A,_,trans⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  refine ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,fl,flip,max D A,dp.trans_le (le_max_left _ _),?_⟩
  intro r big b
  have rd:D≤r:=(le_max_left _ _).trans big
  have ra:A≤r:=(le_max_right _ _).trans big
  obtain ⟨g,v,law⟩:=make r rd
  cases b with
  | false => exact ⟨g,v,law⟩
  | true =>
    let fg:C(unitInterval×Ici r,s.carrier):=⟨fun z=>f (g z), f.continuous.comp g.continuous⟩
    let fv:C(unitInterval×Ici r,s.carrier):=⟨fun z=>f (v z), f.continuous.comp v.continuous⟩
    refine ⟨fg,fv,?_⟩
    intro t R
    have rr:r≤(R:ℝ):=R.2
    have rp:0<(R:ℝ):=dp.trans_le (rd.trans rr)
    have qg:Q (fg (t,R))= -((R:ℝ) • β t):=((fl (g (t,R))).1).trans (congrArg Neg.neg (law t R).1)
    have qv:Q (fv (t,R))= -((R:ℝ) • β t):=((fl (v (t,R))).1).trans (congrArg Neg.neg (law t R).2.1)
    have hg:H (fg (t,R))=H (g (t,R)):=(fl (g (t,R))).2
    have hv:H (fv (t,R))=H (v (t,R)):=(fl (v (t,R))).2
    have reg(q:s.carrier)(qp:Q q= -((R:ℝ) • β t))(height:|H q|≤(R:ℝ)/2):inner ℝ m (N q)≠0:=by
      have len:‖Q q‖=(R:ℝ):=by rw [qp,norm_neg,norm_smul,(geom t).1,mul_one,Real.norm_of_nonneg rp.le]
      exact trans R (ra.trans rr) q (by change (R:ℝ)/2≤‖Q q‖;rw [len];linarith) (by change ‖Q q‖≤2*(R:ℝ);rw [len];linarith)
        (by change |H q|≤_;linarith only [height,rp])
    obtain ⟨_,_,gp,vn,gl,vl,_,_⟩:=law t R
    refine ⟨qg,qv,hg.symm ▸ gp,hv.symm ▸ vn,hg.symm ▸ gl,hv.symm ▸ vl,
      reg _ qg (hg.symm ▸ gl),reg _ qv (hv.symm ▸ vl)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_signed_physical_half_planes_have_genuine_positive_and_negative_material_walls_at_every_sufficiently_large_radius
