import TwoAxisHelicoid.PaperNullCircleCutSquareRoot

/-! Finite disjoint compact curves have genuinely disjoint normal bands,
which may be chosen inside any specified open neighborhood of each curve. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
theorem finite_disjoint_compacts_have_disjoint_opens {J : Type} [Finite J] (S : J→Set Y)
    (compact : ∀ j,IsCompact (S j)) (apart : Pairwise (fun i j=>Disjoint (S i) (S j))) :
    ∃ W : J→Set Y,(∀ j,IsOpen (W j)) ∧ (∀ j,S j⊆W j) ∧ Pairwise (fun i j=>Disjoint (W i) (W j)) := by
  classical
  have choosePair (i j : J) : ∃ A B : Set Y,IsOpen A ∧ IsOpen B ∧ S i⊆A ∧ S j⊆B ∧ (i≠j → Disjoint A B) := by
    by_cases d : i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun ne=>(ne d).elim⟩
    · obtain ⟨A,B,oa,ob,ia,jb,empty⟩ := SeparatedNhds.of_isCompact_isCompact (compact i) (compact j) (apart d)
      exact ⟨A,B,oa,ob,ia,jb,fun _=>empty⟩
  choose A B oa ob ia jb sep using choosePair
  let W := fun i=>⋂ j,A i j ∩ B j i
  refine ⟨W,fun i=>isOpen_iInter_of_finite (fun j=>(oa i j).inter (ob j i)),fun i x hx=>mem_iInter.mpr
    (fun j=>⟨ia i j hx,jb j i hx⟩),?_⟩
  intro i j ij
  exact (sep i j ij).mono (fun x hx=>(mem_iInter.mp hx j).1) (fun x hx=>(mem_iInter.mp hx i).2)

def SpinAnnularCollar.closedBand {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u) : Set Y :=
  K.chart '' ((univ:Set OrientationCircle) ×ˢ Icc (-1:ℝ) 1)

theorem SpinAnnularCollar.cut_eq_base_off_band {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    {y : Y} (outside : y∉K.closedBand) : K.cut y=((1/2:ℝ):OrientationCircle) := by
  change K.cutFun y=_
  by_cases h : y∈K.chart.target
  · rw [SpinAnnularCollar.cutFun,ite_eq_left h]
    apply spinCollarCutCoordinate_eq_base
    intro m
    exact outside ⟨K.chart.symm y,⟨mem_univ _,⟨m.1.le,m.2.le⟩⟩,K.chart.right_inv h⟩
  · simp [SpinAnnularCollar.cutFun,h]

omit [T2Space Y] in
theorem SpinAnnularCollar.shrink_into_open {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (W : Set Y) (op : IsOpen W) (core : range u⊆W) :
    ∃ (L : SpinAnnularCollar u) (d : ℝ),0<d ∧
      (∀ p,L.chart p=K.chart (p.1,d*p.2)) ∧ L.closedBand⊆W := by
  let O := K.chart.source ∩ K.chart ⁻¹' W
  have oo : IsOpen O := K.chart.isOpen_inter_preimage op
  have sub : (univ:Set OrientationCircle) ×ˢ ({0}:Set ℝ) ⊆ O := by
    rintro ⟨q,r⟩ ⟨_,hr⟩
    obtain rfl : r=0 := hr
    exact ⟨K.source ⟨mem_univ _,by norm_num⟩,by change K.chart (q,0)∈W;rw [K.center];exact core (mem_range_self q)⟩
  obtain ⟨A,B,_,ob,all,zB,safe⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton oo sub
  obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (zB (mem_singleton _)))
  let d := ε/2
  have dp : 0<d := half_pos ep
  let H := (Homeomorph.refl OrientationCircle).prodCongr (Homeomorph.mulLeft₀ d dp.ne')
  let g := H.toOpenPartialHomeomorph.trans K.chart
  have hit (q : OrientationCircle) (r : ℝ) (mem : r∈Icc (-1:ℝ) 1) : (q,d*r)∈O := by
    refine safe ⟨all (mem_univ _),ball ?_⟩
    change dist (d*r) 0<ε
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos dp]
    have h := abs_le.mpr mem
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left h ep.le]
  let L : SpinAnnularCollar u := ⟨g,fun ⟨q,r⟩ m=>⟨mem_univ _,(hit q r m.2).1⟩,fun q=>by
    change K.chart (q,d*0)=_
    rw [mul_zero,K.center]⟩
  exact ⟨L,d,dp,fun _=>rfl,fun _ ⟨⟨q,r⟩,m,e⟩=>e ▸ (hit q r m.2).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.shrink_into_open
