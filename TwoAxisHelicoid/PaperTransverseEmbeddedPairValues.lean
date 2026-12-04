import TwoAxisHelicoid.PaperGoodFamilyTransport

/-! The multiple values of a pair of embedded circles are exactly the ordinary
geometric intersection points. Transversality on a surface implies finiteness. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinCurvesMutuallyTransverse (u v : C(OrientationCircle,Y)) : Prop :=
  ∀ s t : ℝ,u (s:OrientationCircle)=v (t:OrientationCircle) →
    let c := chartAt ℂ (u (s:OrientationCircle))
    crossingDeterminant (deriv (c ∘ circleRealParameter u) s) (deriv (c ∘ circleRealParameter v) t)≠0

theorem spinCurvesMutuallyTransverse.swap {u v : C(OrientationCircle,Y)} (tr : spinCurvesMutuallyTransverse u v) :
    spinCurvesMutuallyTransverse v u := by
  intro s t hit
  let c := chartAt ℂ (v (s:OrientationCircle))
  change crossingDeterminant (deriv (c ∘ circleRealParameter v) s) (deriv (c ∘ circleRealParameter u) t)≠0
  have h : crossingDeterminant (deriv (c ∘ circleRealParameter u) t) (deriv (c ∘ circleRealParameter v) s)≠0 := by
    dsimp only [c]
    rw [hit]
    exact tr t s hit.symm
  intro bad
  apply h
  unfold crossingDeterminant at bad ⊢
  linarith

theorem transverse_circle_intersection_finite [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] (u v : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (tr : spinCurvesMutuallyTransverse u.map v.map) : (range u.map ∩ range v.map).Finite := by
  let P : Set (OrientationCircle × OrientationCircle) := {q | u.map q.1=v.map q.2}
  have closed : IsClosed P := isClosed_eq (u.map.continuous.comp continuous_fst) (v.map.continuous.comp continuous_snd)
  have finite : P.Finite := by
    apply closed.isCompact.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro ⟨x,y⟩ hxy
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨ε,ep,only⟩ := surface_transverse_coincidence_isolated su sv a b hxy (tr a b hxy)
    let q := fun t : ℝ=>(t:OrientationCircle)
    have op (t : ℝ) : IsOpen (q '' ball t ε) := (QuotientAddGroup.isOpenMap_coe : IsOpenMap q) _ isOpen_ball
    refine ⟨(q '' ball a ε) ×ˢ (q '' ball b ε),(op a).prod (op b),?_⟩
    ext z
    constructor
    · rintro ⟨⟨⟨t,ht,et⟩,⟨s,hs,es⟩⟩,hd⟩
      have eq : u.map (q t)=v.map (q s) := (congrArg u.map et).trans (hd.trans (congrArg v.map es.symm))
      obtain ⟨ea,eb⟩ := only t ht s hs eq
      exact Prod.ext (et.symm.trans (congrArg q ea)) (es.symm.trans (congrArg q eb))
    · rintro rfl
      exact ⟨⟨⟨a,mem_ball_self ep,rfl⟩,⟨b,mem_ball_self ep,rfl⟩⟩,hxy⟩
  apply (finite.image (fun z=>u.map z.1)).subset
  rintro p ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact ⟨(a,b),ha.trans hb.symm,ha⟩

def spinBoolFamily (u v : RegularSpinCurve Y) : Bool→RegularSpinCurve Y
  | true => u
  | false => v

theorem spinBoolFamily_params (u v : RegularSpinCurve Y) :
    SpinFiberParam (spinFamilyMap (spinBoolFamily u v)) (Sum.elim (⇑u.map) (⇑v.map)) := by
  let e : SpinFamilyDomain Bool ≃ OrientationCircle ⊕ OrientationCircle :=
    { toFun := fun x=>match x with
        | ⟨true,t⟩ => Sum.inl t
        | ⟨false,t⟩ => Sum.inr t
      invFun := Sum.elim (fun t=>⟨true,t⟩) (fun t=>⟨false,t⟩)
      left_inv := by rintro ⟨(_|_),t⟩ <;> rfl
      right_inv := by rintro (t|t) <;> rfl }
  refine ⟨e,?_⟩
  rintro ⟨(_|_),t⟩ <;> rfl

theorem paired_injections_intersections {X Z W : Type} (u : X→W) (v : Z→W)
    (iu : Function.Injective u) (iv : Function.Injective v) :
    spinCurveMultipleImage (Sum.elim u v)=range u ∩ range v ∧
    ∀ a b c,spinNoTripleAt (Sum.elim u v) a b c := by
  constructor
  · ext p
    constructor
    · rintro ⟨(a|a),(b|b),ab,ea,eb⟩
      · exact (ab (congrArg Sum.inl (iu (ea.trans eb.symm)))).elim
      · exact ⟨⟨a,ea⟩,⟨b,eb⟩⟩
      · exact ⟨⟨b,eb⟩,⟨a,ea⟩⟩
      · exact (ab (congrArg Sum.inr (iv (ea.trans eb.symm)))).elim
    · rintro ⟨⟨a,e⟩,⟨b,f⟩⟩
      exact ⟨Sum.inl a,Sum.inr b,Sum.inl_ne_inr,e,f⟩
  · rintro (a|a) (b|b) (c|c) ab ac bc e f <;>
      first | exact ab (congrArg Sum.inl (iu e)) | exact ab (congrArg Sum.inr (iv e))
            | exact ac (congrArg Sum.inl (iu f)) | exact ac (congrArg Sum.inr (iv f))
            | exact bc (congrArg Sum.inl (iu (e.symm.trans f))) | exact bc (congrArg Sum.inr (iv (e.symm.trans f)))

theorem embedded_pair_good_family [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] (u v : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (iu : Function.Injective u.map) (iv : Function.Injective v.map) (tr : spinCurvesMutuallyTransverse u.map v.map) :
    GoodOrdinarySpinFamily (spinBoolFamily u v) := by
  have p := spinBoolFamily_params u v
  obtain ⟨M,no⟩ := paired_injections_intersections (⇑u.map) (⇑v.map) iu iv
  refine ⟨?_,?_,(p.multipleImage.trans M) ▸ transverse_circle_intersection_finite u v su sv tr,p.noTriple no⟩
  · rintro (_|_) <;> first | exact su | exact sv
  · rintro (_|_) (_|_) s t ne e
    · exact (ne (congrArg (Sigma.mk false) (iv e))).elim
    · exact tr.swap s t e
    · exact tr s t e
    · exact (ne (congrArg (Sigma.mk true) (iu e))).elim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_pair_good_family
