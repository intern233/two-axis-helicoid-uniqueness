import TwoAxisHelicoid.PaperNullCircleCutSquareRoot
/-! Both sides of an actual zero-homology embedded circle. Their common
frontier is exactly the curve, and the normal collar determines the sign
on the two sides uniformly. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

theorem spinCircle_im_zero_iff_square (z : Circle) : (z:ℂ).im=0 ↔ z^2=1 := by
  constructor
  · intro im
    have norm := Complex.normSq_eq_norm_sq (z:ℂ)
    rw [Complex.normSq_apply,Circle.norm_coe,one_pow,im,mul_zero,add_zero] at norm
    apply Circle.ext
    change (z:ℂ)^2=1
    apply Complex.ext
    · simpa only [pow_two,Complex.mul_re,im,mul_zero,sub_zero,Complex.one_re] using norm
    · simp [pow_two,Complex.mul_im,im]
  · intro sqone
    rcases (circle_square_fibers z 1).mp (by simpa using sqone) with rfl|e
    · simp
    · simp [e]

theorem spin_exp_im (r : ℝ) : (Circle.exp r:ℂ).im=Real.sin r := by
  simp [Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_sin]

theorem SpinAnnularCollar.normalized_cut_lift {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (s : C(Y,Circle)) (hs : ∀ y,(s y)^2=AddCircle.toCircle (K.cut y)) :
    ∃ t : C(Y,Circle),(∀ y,(t y)^2=AddCircle.toCircle (K.cut y)) ∧
      ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 → t (K.chart (q,r))=Circle.exp (Real.pi*r/2) := by
  obtain ⟨σ,sign,formula⟩ := K.lift_normal_formula s hs
  let t : C(Y,Circle) := ⟨fun y=>σ⁻¹*s y,continuous_const.mul s.continuous⟩
  refine ⟨t,fun y=>?_,fun q r hr=>?_⟩
  · have eq : σ^2=1 := by rcases sign with rfl|rfl <;> simp
    change (σ⁻¹*s y)^2=_
    rw [mul_pow,inv_pow,eq,inv_one,one_mul,hs]
  · change σ⁻¹*s (K.chart (q,r))=_
    rw [formula q r hr,inv_mul_cancel_left]

theorem SpinAnnularCollar.has_two_open_sides {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (s : C(Y,Circle)) (hs : ∀ y,(s y)^2=AddCircle.toCircle (K.cut y)) :
    ∃ U V : Set Y,IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V=(range u)ᶜ ∧
      frontier U=range u ∧ frontier V=range u := by
  obtain ⟨t,eq,formula⟩ := K.normalized_cut_lift s hs
  let f := fun y=>(t y:ℂ).im
  have fc : Continuous f := Complex.continuous_im.comp (continuous_subtype_val.comp t.continuous)
  let U := {y | 0<f y}
  let V := {y | f y<0}
  have ou : IsOpen U := isOpen_lt continuous_const fc
  have ov : IsOpen V := isOpen_lt fc continuous_const
  have cut (y : Y) : f y=0 ↔ y∈range u := by
    change (t y:ℂ).im=0 ↔ _
    rw [spinCircle_im_zero_iff_square,eq,←AddCircle.toCircle_zero (T:=(1:ℝ)),(AddCircle.injective_toCircle one_ne_zero).eq_iff]
    exact Set.ext_iff.mp K.cut_zero_fiber y
  have touch (q : OrientationCircle) : u q∈closure U ∧ u q∈closure V := by
    have both (W : Set Y) (ow : IsOpen W) (mem : u q∈W) : (W ∩ U).Nonempty ∧ (W ∩ V).Nonempty := by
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
      have fpos : 0<f (ray r) := by
        change 0<(t (K.chart (q,r)):ℂ).im
        rw [formula q r ⟨by linarith,r1.le⟩,spin_exp_im]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr r1)])
      have fneg : f (ray (-r))<0 := by
        change (t (K.chart (q,-r)):ℂ).im<0
        rw [formula q (-r) ⟨by linarith,by linarith⟩,spin_exp_im]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [mul_pos Real.pi_pos rp])
          (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr r1)])
      exact ⟨⟨ray r,sub ⟨lt_trans ha rp,rb⟩,fpos⟩,⟨ray (-r),sub ⟨by linarith,by linarith⟩,fneg⟩⟩
    exact ⟨mem_closure_iff.mpr (fun W hw hq=>(both W hw hq).1),mem_closure_iff.mpr (fun W hw hq=>(both W hw hq).2)⟩
  have disj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro y hu hv
    exact (lt_irrefl (f y)) (lt_trans (show f y<0 from hv) (show 0<f y from hu))
  refine ⟨U,V,ou,ov,disj,?_,?_,?_⟩
  · ext y
    change (0<f y ∨ f y<0) ↔ y∉range u
    rw [←cut y]
    exact ⟨fun h=>h.elim (fun pos=>ne_of_gt pos) (fun neg=>ne_of_lt neg),fun ne=>(lt_or_gt_of_ne ne).symm⟩
  · rw [ou.frontier_eq]
    ext y
    constructor
    · rintro ⟨hc,hn⟩
      apply (cut y).mp
      have ge : 0≤f y := closure_minimal (fun z (hz : z∈U)=>le_of_lt hz) (isClosed_le continuous_const fc) hc
      exact le_antisymm (le_of_not_gt hn) ge
    · rintro ⟨q,rfl⟩
      exact ⟨(touch q).1,fun h=>(ne_of_gt h) ((cut _).mpr (mem_range_self q))⟩
  · rw [ov.frontier_eq]
    ext y
    constructor
    · rintro ⟨hc,hn⟩
      apply (cut y).mp
      have le : f y≤0 := closure_minimal (fun z (hz : z∈V)=>le_of_lt hz) (isClosed_le fc continuous_const) hc
      exact le_antisymm le (le_of_not_gt hn)
    · rintro ⟨q,rfl⟩
      exact ⟨(touch q).2,fun h=>(ne_of_lt h) ((cut _).mpr (mem_range_self q))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.has_two_open_sides
