import TwoAxisHelicoid.FirstContactTangentPlanes

namespace TwoAxisHelicoid
open Set Filter Topology Module
open scoped Topology ContDiff

/-- A transverse intersection of two independently moving regular
families persists under small changes of their common parameter. -/
theorem transverse_two_family_intersection_persists {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F G : ℝ × E → V} {t : ℝ} {a b : E}
    (meet : F (t,a)=G (t,b))
    (fa : ContDiffAt ℝ 1 F (t,a)) (gb : ContDiffAt ℝ 1 G (t,b))
    (transverse : ∀ y : V, ∃ u v : E,
      fderiv ℝ (fun z => F (t,z)) a u-fderiv ℝ (fun z => G (t,z)) b v=y)
    {U W : Set E} (un : U∈𝓝 a) (wn : W∈𝓝 b) :
    ∀ᶠ s in 𝓝 t, ∃ u∈U, ∃ v∈W, F (s,u)=G (s,v) := by
  let T := ContinuousLinearMap.fst ℝ ℝ (E × E)
  let P := ContinuousLinearMap.snd ℝ ℝ (E × E)
  let A := (ContinuousLinearMap.fst ℝ E E).comp P
  let B := (ContinuousLinearMap.snd ℝ E E).comp P
  let j := ContinuousLinearMap.inr ℝ ℝ E
  let D := fderiv ℝ F (t,a)
  let H := fderiv ℝ G (t,b)
  let J := T.prod ((D.comp (T.prod A))-(H.comp (T.prod B)))
  let Q := fun q : ℝ × (E × E) => (q.1,F (q.1,q.2.1)-G (q.1,q.2.2))
  let x : ℝ × (E × E) := (t,a,b)
  have dQ : HasStrictFDerivAt Q J x :=
    T.hasStrictFDerivAt.prodMk ((fa.hasStrictFDerivAt one_ne_zero |>.comp x (T.prod A).hasStrictFDerivAt).sub
      (gb.hasStrictFDerivAt one_ne_zero |>.comp x (T.prod B).hasStrictFDerivAt))
  have slice (K : ℝ × E → V) (z : E) (h : ContDiffAt ℝ 1 K (t,z)) :
      fderiv ℝ (fun w => K (t,w)) z=(fderiv ℝ K (t,z)).comp j := by
    have dj : HasFDerivAt (fun w : E => (t,w)) j z :=
      (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
    exact ((h.differentiableAt one_ne_zero).hasFDerivAt.comp z dj).fderiv
  have onto : Function.Surjective J := by
    rintro ⟨s,y⟩
    obtain ⟨u,v,h⟩ := transverse (y-(D (s,0)-H (s,0)))
    rw [slice F a fa,slice G b gb] at h
    change D (0,u)-H (0,v)=_ at h
    refine ⟨(s,u,v),Prod.ext rfl ?_⟩
    change D (s,u)-H (s,v)=y
    have split (w : E) : (s,w)=(s,0)+(0,w) := by simp
    rw [split u,split v,map_add,map_add]
    calc
      _ = (D (0,u)-H (0,v))+(D (s,0)-H (s,0)) := by abel
      _ = y := eq_sub_iff_add_eq.mp h
  have image : Q '' {q : ℝ × (E × E) | q.2.1∈U ∧ q.2.2∈W}∈𝓝 (t,(0:V)) := by
    have atx : Q x=(t,0) := Prod.ext rfl (sub_eq_zero.mpr meet)
    rw [←atx,←dQ.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)]
    apply Filter.image_mem_map
    have c₁ : ContinuousAt (fun q : ℝ × (E × E) => q.2.1) x :=
      continuous_fst.continuousAt.comp continuous_snd.continuousAt
    have c₂ : ContinuousAt (fun q : ℝ × (E × E) => q.2.2) x :=
      continuous_snd.continuousAt.comp continuous_snd.continuousAt
    filter_upwards [c₁ un,c₂ wn] with q hu hw using ⟨hu,hw⟩
  have line : ContinuousAt (fun s : ℝ => (s,(0:V))) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [line image] with s hs
  obtain ⟨⟨s',u,v⟩,⟨hu,hv⟩,h⟩ := hs
  have ht : s'=s := congrArg Prod.fst h
  subst s'
  exact ⟨u,hu,v,hv,sub_eq_zero.mp (congrArg Prod.snd h)⟩

theorem two_family_tangent_planes_at_first_contact {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {F G : ℝ × E → V} {t : ℝ} {a b : E}
    (meet : F (t,a)=G (t,b))
    (fa : ContDiffAt ℝ 1 F (t,a)) (gb : ContDiffAt ℝ 1 G (t,b))
    (ia : Function.Injective (fderiv ℝ (fun z => F (t,z)) a))
    (ib : Function.Injective (fderiv ℝ (fun z => G (t,z)) b))
    (dimension : finrank ℝ V=finrank ℝ E+1)
    {U W : Set E} (un : U∈𝓝 a) (wn : W∈𝓝 b)
    (separated : ∃ᶠ s in 𝓝 t, ∀ u∈U, ∀ v∈W, F (s,u)≠G (s,v)) :
    (fderiv ℝ (fun z => F (t,z)) a).range=(fderiv ℝ (fun z => G (t,z)) b).range := by
  by_contra different
  have persistent := transverse_two_family_intersection_persists meet fa gb
    (difference_surjective_of_distinct_tangent_planes _ _ ia ib dimension different) un wn
  obtain ⟨s,sep,u,hu,v,hv,equal⟩ := (separated.and_eventually persistent).exists
  exact sep u hu v hv equal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.two_family_tangent_planes_at_first_contact
