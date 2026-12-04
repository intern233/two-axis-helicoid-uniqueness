import TwoAxisHelicoid.PaperNullEmbeddedMulticurveLevelFunction

/-! An actual mod-two null embedded multicurve in a connected spin surface
is the common frontier of disjoint complementary open sets. Both closures
are compact for a compact ambient Riemann surface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y]

theorem spin_function_sign_frontiers (f : C(Y,ℝ)) (S : Set Y) (zeros : f ⁻¹' {0}=S)
    (touch : ∀ y∈S,y∈closure {z | 0<f z} ∧ y∈closure {z | f z<0}) :
    ∃ U V : Set Y,IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V=Sᶜ ∧ frontier U=S ∧ frontier V=S := by
  let U := {y | 0<f y}
  let V := {y | f y<0}
  have ou : IsOpen U := isOpen_lt continuous_const f.continuous
  have ov : IsOpen V := isOpen_lt f.continuous continuous_const
  have cut (y : Y) : f y=0 ↔ y∈S := Set.ext_iff.mp zeros y
  have disj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro y hu hv
    exact (lt_irrefl (f y)) (lt_trans (show f y<0 from hv) (show 0<f y from hu))
  refine ⟨U,V,ou,ov,disj,?_,?_,?_⟩
  · ext y
    change (0<f y ∨ f y<0) ↔ y∉S
    rw [←cut y]
    exact ⟨fun h=>h.elim (fun pos=>ne_of_gt pos) (fun neg=>ne_of_lt neg),fun ne=>(lt_or_gt_of_ne ne).symm⟩
  · rw [ou.frontier_eq]
    ext y
    constructor
    · rintro ⟨hc,hn⟩
      apply (cut y).mp
      have ge : 0≤f y := closure_minimal (fun z (hz : z∈U)=>le_of_lt hz) (isClosed_le continuous_const f.continuous) hc
      exact le_antisymm (le_of_not_gt hn) ge
    · intro h
      exact ⟨(touch y h).1,fun wrong=>(ne_of_gt wrong) ((cut y).mpr h)⟩
  · rw [ov.frontier_eq]
    ext y
    constructor
    · rintro ⟨hc,hn⟩
      apply (cut y).mp
      have le : f y≤0 := closure_minimal (fun z (hz : z∈V)=>le_of_lt hz) (isClosed_le f.continuous continuous_const) hc
      exact le_antisymm le (le_of_not_gt hn)
    · intro h
      exact ⟨(touch y h).2,fun wrong=>(ne_of_lt wrong) ((cut y).mpr h)⟩

theorem SpinAnnularCollar.sine_touches_both_sides {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (f : C(Y,ℝ)) (e : ℝ) (sign : e=1 ∨ e= -1)
    (formula : ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1→f (K.chart (q,r))=e*Real.sin (Real.pi*r/2))
    (q : OrientationCircle) : u q∈closure {z | 0<f z} ∧ u q∈closure {z | f z<0} := by
  have both (W : Set Y) (ow : IsOpen W) (mem : u q∈W) :
      (W ∩ {z | 0<f z}).Nonempty ∧ (W ∩ {z | f z<0}).Nonempty := by
    let ray := fun r : ℝ=>K.chart (q,r)
    have zm : (q,(0:ℝ))∈K.chart.source := K.source ⟨mem_univ _,by norm_num⟩
    have c0 : ContinuousAt ray 0 := (K.chart.continuousAt zm).comp (continuous_const.prodMk continuous_id).continuousAt
    have wn : ray ⁻¹' W ∈ 𝓝 (0:ℝ) := c0 (ow.mem_nhds (by change K.chart (q,0)∈W;rw [K.center];exact mem))
    obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp wn
    let r := min (min (-a) b) 1/2
    have rp : 0<r := div_pos (lt_min (lt_min (neg_pos.mpr ha) hb) one_pos) (by norm_num)
    have ra : r< -a := by dsimp [r] at *;linarith [min_le_left (min (-a) b) 1,min_le_left (-a) b]
    have rb : r<b := by dsimp [r] at *;linarith [min_le_left (min (-a) b) 1,min_le_right (-a) b]
    have r1 : r<1 := by dsimp [r];linarith [min_le_right (min (-a) b) 1]
    have sn : 0<Real.sin (Real.pi*r/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr r1)])
    have sq : Real.sin (Real.pi*(-r)/2)<0 := Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [mul_pos Real.pi_pos rp])
      (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr r1)])
    have p : f (ray r)=e*Real.sin (Real.pi*r/2) := formula q r ⟨by linarith,r1.le⟩
    have n : f (ray (-r))=e*Real.sin (Real.pi*(-r)/2) := formula q (-r) ⟨by linarith,by linarith⟩
    have wp : ray r∈W := sub ⟨lt_trans ha rp,rb⟩
    have wn' : ray (-r)∈W := sub ⟨by linarith,by linarith⟩
    rcases sign with rfl|rfl
    · exact ⟨⟨_,wp,by change 0<f (ray r);rw [p,one_mul];exact sn⟩,⟨_,wn',by change f (ray (-r))<0;rw [n,one_mul];exact sq⟩⟩
    · exact ⟨⟨_,wn',by change 0<f (ray (-r));rw [n,neg_one_mul];linarith⟩,
        ⟨_,wp,by change f (ray r)<0;rw [p,neg_one_mul];linarith⟩⟩
  exact ⟨mem_closure_iff.mpr (fun W hw hq=>(both W hw hq).1),mem_closure_iff.mpr (fun W hw hq=>(both W hw hq).2)⟩

variable [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

include hμ in
theorem null_spin_multicurve_has_two_open_sides
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) :
    ∃ U V : Set Y,IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V=(⋃ j,range (u j).curve.map)ᶜ ∧
      frontier U=(⋃ j,range (u j).curve.map) ∧ frontier V=(⋃ j,range (u j).curve.map) := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let gen := connected_spin_surface_generated_by_embedded_circles E μ hμ
  obtain ⟨K,f,_,zeros,normal⟩ := null_embedded_multicurve_has_global_level_function gen u apart null
  apply spin_function_sign_frontiers f _ zeros
  intro y hy
  obtain ⟨j,q,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨e,sign,h⟩ := normal j
  exact (K j).sine_touches_both_sides f e sign h q

include hμ in
theorem compact_null_spin_multicurve_bounds_compact_sides [CompactSpace Y]
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) :
    ∃ U V : Set Y,IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ IsCompact (closure U) ∧ IsCompact (closure V) ∧
      U ∪ V=(⋃ j,range (u j).curve.map)ᶜ ∧ frontier U=(⋃ j,range (u j).curve.map) ∧ frontier V=(⋃ j,range (u j).curve.map) := by
  obtain ⟨U,V,ou,ov,d,all,left,right⟩ := null_spin_multicurve_has_two_open_sides E μ hμ u apart null
  exact ⟨U,V,ou,ov,d,isClosed_closure.isCompact,isClosed_closure.isCompact,all,left,right⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_null_spin_multicurve_bounds_compact_sides
