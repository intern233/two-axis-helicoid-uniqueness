import TwoAxisHelicoid.PaperTwoAxisIndependentPeriods
import TwoAxisHelicoid.TorusReversedCirclesFixedPoints

/-! The actual product of the two Schwarz half-turns has an off-axis
fixed point. In spatial coordinates the raw surface meets the normal
axis away from the origin. No end or conformal compactification is used. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Topology Function

theorem paper_normal_axis_nonzero_intersection (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ t : ℝ, t≠0 ∧ (![0,t,0] : Fin 3 → ℝ)∈range s.position := by
  classical
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨o,_,_,f,g,origin,_,_,_,_,_,_,_,_,fmove,gmove,_⟩ :=
    paper_coordinate_axes_compactification s horizontal vertical
  obtain ⟨γX,γZ,ξ,η,a,b,_,_,lineX,lineZ,closedξ,closedη,lξ,lη,ha,hb,pξ,pη,independent⟩ :=
    paper_two_axes_independent_topological_periods s horizontal vertical
  let J := f.trans g
  have move (p : s.carrier) : s.position (J p)=![-s.position p 0,s.position p 1,-s.position p 2] := by
    change s.position (g (f p))=_
    rw [gmove,fmove]
    ext j
    fin_cases j <;> simp [halfTurnX,halfTurnZ]
  have reverseX (t : ℝ) : J (γX t)=γX (-t) := by
    apply s.closedEmbedding.injective
    rw [move,lineX,lineX]
    simp
  have reverseZ (t : ℝ) : J (γZ t)=γZ (-t) := by
    apply s.closedEmbedding.injective
    rw [move,lineZ,lineZ]
    simp
  have reversedBar (γ : ℝ → s.carrier) (reverse : ∀ t, J (γ t)=γ (-t)) (p : OnePoint ℝ) :
      J.onePointCongr (OnePoint.map γ p)=OnePoint.map γ ((Homeomorph.neg ℝ).onePointCongr p) := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) (reverse p)
  let T := s.topologicalCompactification
  let H := onePointRealOrientationCircle
  let k := H.symm.trans ((Homeomorph.neg ℝ).onePointCongr.trans H)
  let u := T ∘ OnePoint.map γX ∘ H.symm
  let v := T ∘ OnePoint.map γZ ∘ H.symm
  let F := T.symm.trans (J.onePointCongr.trans T)
  have reversed (γ : ℝ → s.carrier) (reverse : ∀ t, J (γ t)=γ (-t)) (q : OrientationCircle) :
      F ((T ∘ OnePoint.map γ ∘ H.symm) q)=(T ∘ OnePoint.map γ ∘ H.symm) (k q) := by
    change T (J.onePointCongr (T.symm (T (OnePoint.map γ (H.symm q)))))=
      T (OnePoint.map γ (H.symm (H ((Homeomorph.neg ℝ).onePointCongr (H.symm q)))))
    rw [T.symm_apply_apply,H.symm_apply_apply,reversedBar γ reverse]
  obtain ⟨q,injective,fixed⟩ := torus_reversing_independent_circles_four_fixed_points
    s.modelTorus F F.continuous u v ξ η closedξ.continuous closedη.continuous
    lξ lη a b ha hb pξ pη independent k onePoint_real_negation_circle_degree
    (reversed γX reverseX) (reversed γZ reverseZ)
  have outside : ∃ i, q i≠T (o : OnePoint s.carrier) ∧ q i≠T OnePoint.infty := by
    by_contra none
    have subset : Finset.univ.image q⊆{T (o : OnePoint s.carrier),T OnePoint.infty} := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      simp only [not_exists,not_and,not_not] at none
      by_cases h : q i=T (o : OnePoint s.carrier)
      · simp [h]
      · simp [none i h]
    have bound := Finset.card_le_card subset
    have card : (Finset.univ.image q).card=4 := by
      rw [Finset.card_image_iff.mpr (fun _ _ _ _ equal => injective equal)]
      decide
    have two : ({T (o : OnePoint s.carrier),T OnePoint.infty} : Finset _).card≤2 :=
      Finset.card_le_two
    omega
  obtain ⟨i,noOrigin,noInfinity⟩ := outside
  have neInfinity : T.symm (q i)≠OnePoint.infty := by
    intro h
    apply noInfinity
    have := congrArg T h
    simpa only [T.apply_symm_apply] using this
  obtain ⟨p,hp⟩ := OnePoint.ne_infty_iff_exists.mp neInfinity
  have qi : q i=T (p : OnePoint s.carrier) := by
    simpa only [T.apply_symm_apply] using congrArg T hp.symm
  have fixedP : J p=p := by
    have equal := fixed i
    rw [qi] at equal
    change T (J.onePointCongr (T.symm (T (p : OnePoint s.carrier))))=T (p : OnePoint s.carrier) at equal
    rw [T.symm_apply_apply] at equal
    exact OnePoint.coe_eq_coe.mp (T.injective equal)
  have spatial := move p
  rw [fixedP] at spatial
  have zeroX : s.position p 0=0 := by
    have eq := congrFun spatial 0
    change s.position p 0= -s.position p 0 at eq
    linarith
  have zeroZ : s.position p 2=0 := by
    have eq := congrFun spatial 2
    change s.position p 2= -s.position p 2 at eq
    linarith
  refine ⟨s.position p 1,?_,p,?_⟩
  · intro zeroY
    have po : p=o := s.closedEmbedding.injective (by
      rw [origin]
      ext j
      fin_cases j <;> simp [zeroX,zeroY,zeroZ])
    exact noOrigin (qi.trans (congrArg (fun r : s.carrier => T (r : OnePoint s.carrier)) po))
  · ext j
    fin_cases j <;> simp [zeroX,zeroZ]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_normal_axis_nonzero_intersection
