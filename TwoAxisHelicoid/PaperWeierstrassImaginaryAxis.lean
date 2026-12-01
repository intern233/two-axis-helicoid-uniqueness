import TwoAxisHelicoid.WeierstrassVerticalDomain
import TwoAxisHelicoid.EllipticFReciprocal

/-!
# The entire fundamental imaginary axis

The reciprocal lattice formula identifies ℘ₜ(iy) with a negative multiple
of the real-axis function of height 1/t. Thus no unproved zero-count or
sign assumption is needed for the imaginary-axis assertions of Lemma 2.8.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology

/-- Exact complex, rather than merely real-part, reciprocal identity. -/
theorem paper_wp_imaginary_reciprocal {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (rhombicPeriodPair t ht).weierstrassP (I*y) =
      -(1/((t:ℂ)^2))*(rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).weierstrassP (y/t:ℝ) := by
  rw [rhombic_weierstrassP_reciprocal ht]
  congr 1
  push_cast
  rw [mul_div_mul_left _ _ I_ne_zero]

theorem paper_wp_imaginary_re_reciprocal {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ((rhombicPeriodPair t ht).weierstrassP (I*y)).re =
      -(1/t^2)*((rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).weierstrassP (y/t:ℝ)).re := by
  rw [paper_wp_imaginary_reciprocal ht]
  have he : -(1/((t:ℂ)^2)) = ((-(1/t^2):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.re_ofReal_mul]

/-- The full half-axis, including the endpoint y=t, is strictly increasing. -/
theorem paper_wp_imaginary_strictMono {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (fun y : ℝ => ((rhombicPeriodPair t ht).weierstrassP (I*y)).re) (Ioc 0 t) := by
  intro x hx y hy hxy
  dsimp only
  rw [paper_wp_imaginary_re_reciprocal ht,paper_wp_imaginary_re_reciprocal ht]
  have hx' : x/t ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hx.1 ht,(div_le_one ht).mpr hx.2⟩
  have hy' : y/t ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hy.1 ht,(div_le_one ht).mpr hy.2⟩
  exact mul_lt_mul_of_neg_left
    (rhombic_weierstrassP_strictAnti_to_one (one_div_pos.mpr ht) hx' hy'
      ((div_lt_div_iff_of_pos_right ht).mpr hxy)) (neg_neg_of_pos (one_div_pos.mpr (sq_pos_of_pos ht)))

/-- The imaginary endpoint is the same real half-period value e(t). -/
theorem paper_wp_imaginary_endpoint {t : ℝ} (ht : 0 < t) :
    (rhombicPeriodPair t ht).weierstrassP (I*t) = (rhombicPeriodPair t ht).weierstrassP 1 := by
  rw [paper_wp_imaginary_reciprocal ht,div_self ht.ne',Complex.ofReal_one,
    rhombic_weierstrassP_one_reciprocal ht]
  ring

theorem paper_wp_imaginary_tendsto_bot {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y : ℝ => ((rhombicPeriodPair t ht).weierstrassP (I*y)).re) (𝓝[>] 0) atBot := by
  have hd : Tendsto (fun y : ℝ => y/t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq,zero_div] using ((continuous_id.div_const t).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds : Tendsto (fun y : ℝ => y/t) (𝓝[>] 0) (𝓝 (0/t)))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_pos hy ht
  have hp := (rhombic_weierstrassP_tendsto_top (one_div_pos.mpr ht)).comp hd
  have hn := hp.const_mul_atTop_of_neg (neg_neg_of_pos (one_div_pos.mpr (sq_pos_of_pos ht)))
  simpa only [paper_wp_imaginary_re_reciprocal ht] using! hn

/-- Every level below e(t) is attained exactly once in the open half-axis. -/
theorem paper_wp_imaginary_level_iff {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∃! y : ℝ, y ∈ Ioo (0:ℝ) t ∧
      ((rhombicPeriodPair t ht).weierstrassP (I*y)).re = u) ↔
      u < ((rhombicPeriodPair t ht).weierstrassP 1).re := by
  let P : ℝ → ℝ := fun y => ((rhombicPeriodPair t ht).weierstrassP (I*y)).re
  have hmono := paper_wp_imaginary_strictMono ht
  constructor
  · rintro ⟨y,hy,_⟩
    have h := hmono ⟨hy.1.1,hy.1.2.le⟩ ⟨ht,le_rfl⟩ hy.1.2
    dsimp only at h
    rw [hy.2,paper_wp_imaginary_endpoint ht] at h
    exact h
  · intro hu
    have hlt : ∀ᶠ y in 𝓝[>] (0:ℝ), P y < u :=
      (paper_wp_imaginary_tendsto_bot ht).eventually (eventually_lt_atBot u)
    have hsmall : ∀ᶠ y in 𝓝[>] (0:ℝ), y < t :=
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
    obtain ⟨y,⟨hy0,hyt⟩,hyp⟩ := ((hpos.and hsmall).and hlt).exists
    have hc : ContinuousOn P (Icc y t) := by
      intro x hx
      have hpos' : 0 < x/t := div_pos (hy0.trans_le hx.1) ht
      have hlt' : x/t < 2 := lt_of_le_of_lt ((div_le_one ht).mpr hx.2) (by norm_num)
      have hbase := (rhombic_weierstrassP_real_hasDerivAt_of_pos (one_div_pos.mpr ht)
        (one_div_pos.mpr ht) hpos' hlt').continuousAt
      have hs := (hbase.comp (f := fun v : ℝ => v/t) (by fun_prop)).const_mul (-(1/t^2))
      simpa only [P,paper_wp_imaginary_re_reciprocal ht] using! hs.continuousWithinAt
    have htop : u < P t := by simpa only [P,paper_wp_imaginary_endpoint ht] using hu
    obtain ⟨a,ha,hap⟩ := intermediate_value_Icc hyt.le hc ⟨hyp.le,htop.le⟩
    have hat : a < t := by
      apply lt_of_le_of_ne ha.2
      intro he
      have hp : P t = u := by simpa only [he] using hap
      exact htop.ne' hp
    refine ⟨a,⟨⟨hy0.trans_le ha.1,hat⟩,hap⟩,?_⟩
    intro b hb
    exact hmono.injOn ⟨hb.1.1,hb.1.2.le⟩ ⟨hy0.trans_le ha.1,ha.2⟩ (hb.2.trans hap.symm)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_wp_imaginary_strictMono
#print axioms TwoAxisHelicoid.paper_wp_imaginary_level_iff
