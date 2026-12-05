import TwoAxisHelicoid.PaperTrueProjectionAndBothOriginalStraightRaysGiveFiniteNodalCountsForEveryMaterialSemicircularGraph
import TwoAxisHelicoid.PaperBothSignedFamiliesOfGenuineExteriorSemicircularSheetsHaveExactProjectionTransversalityAndMiddlePlaneCoverage
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace unitInterval
/-- All large physical polar covers of the central plane can be chosen with
finitely many actual sheets, a finite positive and a finite negative nodal
partition on each interior, and exact coverage on both sides. -/
theorem every_large_true_central_plane_has_a_finite_signed_polar_cover_with_finite_interior_nodal_domains
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    let H:=fun p=>inner ℝ m (X p)
    ∃(u:E3)(P:E3→L[ℝ]ℂ)(β:C(unitInterval,E3)),
      ((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧ (∀r:ℝ,r • u∈s.image) ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      β 0=u ∧ β 1= -u ∧ (∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧
      ∃L:ℝ,0<L ∧ ∀B:ℝ,L≤B→∃(n:ℕ)(g:Bool→Fin n→C(unitInterval×Ici B,s.carrier)),
        (∀b i,Injective (g b i)) ∧
        (∀(b:Bool)(i:Fin n)(t:unitInterval)(r:Ici B),Q (g b i (t,r))=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t)) ∧
        (∀b i,let plus:={v|0<H (g b i v)}∩openMaterialPolarStrip B
              let minus:={v|H (g b i v)<0}∩openMaterialPolarStrip B
              (connectedComponentIn plus '' plus).Finite ∧ (connectedComponentIn minus '' minus).Finite) ∧
        ∀(b:Bool)(t:unitInterval)(r:Ici B)(p:s.carrier),H p=0→
          Q p=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t)→∃i,g b i (t,r)=p:=by
  intro X Q H
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨u,P,β,tag,line,iso,ker,b0,b1,geom,L,lp,make⟩:=
    the_two_finite_signed_families_of_exterior_material_sheets_are_injective_transverse_and_exhaust_every_middle_plane_fiber
      s (N ∘ X) nc unit orth horizontal vertical axis mu tilt
  refine ⟨u,P,β,tag,line,iso,ker,b0,b1,geom,L,lp,?_⟩
  intro B lb
  have bp:0<B:=lp.trans_le lb
  obtain ⟨n,g,inj,data,cover⟩:=make B lb
  refine ⟨n,g,inj,(fun b i t r=>(data b i t r).1),?_,fun b t r p hp hq=>(cover b t r p hp hq).exists⟩
  intro b i
  let Z:C(unitInterval,E3):=if b then -β else β
  let C₀:E3→L[ℝ]ℂ:=if b then -P else P
  have idIso(v:E3):‖fixedNormalProjection m v‖=‖C₀ v‖:=by cases b <;> simpa [C₀] using iso v
  have arg(t:unitInterval):inner ℝ m (Z t)=0 ∧ C₀ (Z t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I):=by
    cases b <;> simpa [Z,C₀] using (geom t).2
  have lineN(a:ℝ):a • (-u)∈s.image:=by rw [smul_neg,←neg_smul];exact line (-a)
  have left(a:ℝ):a • Z 0∈s.image:=by
    cases b
    · change a • β 0∈s.image;rw [b0];exact line a
    · change a • (-β 0)∈s.image;rw [b0];exact lineN a
  have right(a:ℝ):a • Z 1∈s.image:=by
    cases b
    · change a • β 1∈s.image;rw [b1];exact lineN a
    · change a • (-β 1)∈s.image;rw [b1,neg_neg];exact line a
  have gd(t:unitInterval)(r:Ici B):Q (g b i (t,r))=(r:ℝ) • Z t ∧
       |H (g b i (t,r))|≤(r:ℝ)/2 ∧ inner ℝ m (N (X (g b i (t,r))))≠0:=by
    refine ⟨?_,(data b i t r).2.2⟩
    exact (show Q (g b i (t,r))=_ from (data b i t r).1).trans (by cases b <;> simp [Z])
  have counts:=(the_true_polar_projection_over_two_straight_rays_gives_injectivity_and_finite_nodal_domains_for_either_signed_height
    s normal mu tilt C₀ idIso Z arg left right bp (g b i) gd).2
  refine ⟨counts (innerSL ℝ m) (fun _=>rfl),?_⟩
  have other:=counts (-(innerSL ℝ m)) (fun v=>by change |-(inner ℝ m v)|=_;rw [abs_neg])
  simpa only [_root_.neg_apply,innerSL_apply_apply,neg_pos,H] using other
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_true_central_plane_has_a_finite_signed_polar_cover_with_finite_interior_nodal_domains
