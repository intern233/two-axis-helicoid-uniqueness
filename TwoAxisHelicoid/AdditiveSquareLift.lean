import TwoAxisHelicoid.SpinGeneratorCoreRetraction
import TwoAxisHelicoid.PuncturedGeneratorSpinLift

/-! Local primitives have an additive group of deck transformations. Commutativity
closes the four lifts on the boundary of the unquotiented punctured fundamental square. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function
open scoped unitInterval Topology

private theorem closed_square_edges_glue {E : Type*} [TopologicalSpace E]
    (bottom top left right : C(unitInterval,E)) (bl : bottom 0 = left 0)
    (br : bottom 1 = right 0) (tl : top 0 = left 1) (tr : top 1 = right 1) :
    ∃ f : C({z : SpinSquare // SpinSquarePerimeter z}, E),
      (∀ z, z.1.1 = 0 → f z = left z.1.2) ∧
      (∀ z, z.1.1 = 1 → f z = right z.1.2) ∧
      (∀ z, z.1.2 = 0 → f z = bottom z.1.1) ∧
      (∀ z, z.1.2 = 1 → f z = top z.1.1) := by
  classical
  let B := {z : SpinSquare // SpinSquarePerimeter z}
  let f : B → E := fun z => if z.1.1 = 0 then left z.1.2 else
    if z.1.1 = 1 then right z.1.2 else if z.1.2 = 0 then bottom z.1.1 else top z.1.1
  have lft (z : B) (h : z.1.1=0) : f z=left z.1.2 := by simp [f,h]
  have rgt (z : B) (h : z.1.1=1) : f z=right z.1.2 := by simp [f,h]
  have bot (z : B) (h : z.1.2=0) : f z=bottom z.1.1 := by
    by_cases l : z.1.1=0
    · simpa only [h,l,bl] using lft z l
    by_cases r : z.1.1=1
    · simpa only [h,r,br] using rgt z r
    simp [f,h,l,r]
  have up (z : B) (h : z.1.2=1) : f z=top z.1.1 := by
    by_cases l : z.1.1=0
    · simpa only [h,l,tl] using lft z l
    by_cases r : z.1.1=1
    · simpa only [h,r,tr] using rgt z r
    simp [f,h,l,r]
  have cx : Continuous fun z : B => z.1.1 := continuous_fst.comp continuous_subtype_val
  have cy : Continuous fun z : B => z.1.2 := continuous_snd.comp continuous_subtype_val
  let L : Set B := {z | z.1.1=0}
  let R : Set B := {z | z.1.1=1}
  let D : Set B := {z | z.1.2=0}
  let U : Set B := {z | z.1.2=1}
  have hL : IsClosed L := isClosed_eq cx continuous_const
  have hR : IsClosed R := isClosed_eq cx continuous_const
  have hD : IsClosed D := isClosed_eq cy continuous_const
  have hU : IsClosed U := isClosed_eq cy continuous_const
  have fl : ContinuousOn f L := (left.continuous.comp cy).continuousOn.congr lft
  have fr : ContinuousOn f R := (right.continuous.comp cy).continuousOn.congr rgt
  have fd : ContinuousOn f D := (bottom.continuous.comp cx).continuousOn.congr bot
  have fu : ContinuousOn f U := (top.continuous.comp cx).continuousOn.congr up
  have cf := (fl.union_of_isClosed fr hL hR).union_of_isClosed
    (fd.union_of_isClosed fu hD hU) (hL.union hR) (hD.union hU)
  have all : (L ∪ R) ∪ (D ∪ U) = univ := eq_univ_of_forall fun z => by
    rcases z.2 with l|r|b|u
    · exact Or.inl (Or.inl l)
    · exact Or.inl (Or.inr r)
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr u)
  exact ⟨⟨f,continuousOn_univ.mp (all ▸ cf)⟩,lft,rgt,bot,up⟩

/-- An abelian translation action on each fiber trivializes the pullback of a covering
to the unquotiented punctured square. The original marking is purely topological. -/
theorem punctured_square_additive_cover_lift {E A : Type*} [TopologicalSpace E] [AddCommGroup A]
    (L : PeriodPair) (p : E → PuncturedPeriodTorus L) (hp : IsCoveringMap p)
    (shift : A → C(E,E)) (pres : ∀ a x, p (shift a x)=p x)
    (comm : ∀ a b x, shift a (shift b x)=shift b (shift a x))
    (transit : ∀ x y, p x=p y → ∃ a, shift a x=y)
    (base : E) (hbase : p base=puncturedTorusCenter L) :
    ∃ K : C(SpinPuncturedSquare,E), ∀ z, p (K z)=puncturedSpinSquareProjection L z := by
  classical
  let path (i : Fin 2) : C(unitInterval,E) :=
    hp.liftPath (puncturedTorusGeneratorLoop L i) base
      ((puncturedTorusGeneratorLoop L i).source.trans hbase.symm)
  have path0 (i : Fin 2) : path i 0=base := hp.liftPath_zero _ _ _
  have proj (i : Fin 2) (t : unitInterval) : p (path i t)=puncturedTorusGeneratorLoop L i t :=
    congrFun (hp.liftPath_lifts _ _ _) t
  have endpt (i : Fin 2) : p (path i 1)=p base :=
    (proj i 1).trans ((puncturedTorusGeneratorLoop L i).target.trans hbase.symm)
  obtain ⟨a,ha⟩ := transit base (path 0 1) (endpt 0).symm
  obtain ⟨b,hb⟩ := transit base (path 1 1) (endpt 1).symm
  let top := (shift b).comp (path 0)
  let right := (shift a).comp (path 1)
  have top_one : top 1 = right 1 := by
    change shift b (path 0 1) = shift a (path 1 1)
    rw [←ha,←hb,comm]
  obtain ⟨d,leftEq,rightEq,botEq,topEq⟩ := closed_square_edges_glue (path 0) top (path 1) right
    ((path0 0).trans (path0 1).symm)
    (by change path 0 1 = shift a (path 1 0); rw [path0,ha])
    (by change shift b (path 0 0) = path 1 1; rw [path0,hb]) top_one
  have dp (z : {z : SpinSquare // SpinSquarePerimeter z}) : (p (d z)).1=spinSquareTorusMap L z.1 := by
    rcases z.2 with l|r|b'|t'
    · rw [leftEq z l,proj]
      rw [show z.1=(0,z.1.2) from Prod.ext l rfl,spinSquareTorusMap_left]
    · rw [rightEq z r]
      change (p (shift a (path 1 z.1.2))).1=_
      rw [pres,proj,show z.1=(1,z.1.2) from Prod.ext r rfl,spinSquareTorusMap_right]
    · rw [botEq z b',proj,show z.1=(z.1.1,0) from Prod.ext rfl b',spinSquareTorusMap_bottom]
    · rw [topEq z t']
      change (p (shift b (path 0 z.1.1))).1=_
      rw [pres,proj,show z.1=(z.1.1,1) from Prod.ext rfl t',spinSquareTorusMap_top]
  let endMap : C(SpinPuncturedSquare,{z : SpinSquare // SpinSquarePerimeter z}) :=
    ⟨fun z => ⟨(squareRadialFlow 1 z).1,squareRadialFlow_perimeter z⟩,
      (continuous_subtype_val.comp (squareRadialFlow_continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let H : C(unitInterval × SpinPuncturedSquare,PuncturedPeriodTorus L) :=
    ⟨fun z => puncturedSpinSquareProjection L (squareRadialFlow (unitInterval.symm z.1) z.2),
      (puncturedSpinSquareProjection_isQuotientMap L).continuous.comp
        (squareRadialFlow_continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
  have hzero (z : SpinPuncturedSquare) : H (0,z)=p ((d.comp endMap) z) := by
    apply Subtype.ext
    change spinSquareTorusMap L (squareRadialFlow (unitInterval.symm 0) z).1 = _
    rw [unitInterval.symm_zero]
    exact (dp (endMap z)).symm
  let k := hp.liftHomotopy H (d.comp endMap) hzero
  refine ⟨⟨fun z => k (1,z),k.continuous.comp (continuous_const.prodMk continuous_id)⟩,fun z => ?_⟩
  have hk := congrFun (hp.liftHomotopy_lifts H (d.comp endMap) hzero) (1,z)
  change p (k (1,z))=puncturedSpinSquareProjection L (squareRadialFlow (unitInterval.symm 1) z) at hk
  simpa [unitInterval.symm_one,squareRadialFlow_zero] using hk

end TwoAxisHelicoid.Paper
