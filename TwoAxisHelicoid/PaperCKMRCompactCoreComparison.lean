import TwoAxisHelicoid.PaperCKMRSlitComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff

private theorem strict_negative_sublevel_off_core {U K : Set ℂ} (op : IsOpen U)
    (compact : IsCompact K) {f : ℂ → ℝ} (cont : ContinuousOn f K)
    (outside : ∀ z∈K, z∉U → 0≤f z) (nomin : ∀ z∈U, ¬IsLocalMin f z)
    {z : ℂ} (zu : z∈U) (neg : f z<0) :
    ∃ w∈U, ∃ d<0, f w<d ∧ ∀ y∈K, d≤f y := by
  by_cases nk : K.Nonempty
  · obtain ⟨p,pk,mn⟩ := compact.exists_isMinOn nk cont
    by_cases low : f z < f p
    · obtain ⟨d,zd,dm⟩ := exists_between (lt_min neg low)
      exact ⟨z,zu,d,dm.trans_le (min_le_left _ _),zd,fun y hy => (dm.le.trans (min_le_right _ _)).trans (mn hy)⟩
    · have pn := (le_of_not_gt low).trans_lt neg
      have pu : p∈U := Classical.byContradiction fun no => pn.not_ge (outside _ pk no)
      obtain ⟨w,wu,wp⟩ : ∃ w∈U, f w<f p := by
        by_contra! no
        exact (nomin _ pu) (mem_of_superset (op.mem_nhds pu) (fun x hx => no x hx))
      obtain ⟨d,wd,dp⟩ := exists_between wp
      exact ⟨w,wu,d,dp.trans pn,wd,fun y hy => dp.le.trans (mn hy)⟩
  · obtain ⟨d,zd,dn⟩ := exists_between neg
    exact ⟨z,zu,d,dn,zd,fun y hy => (nk ⟨y,hy⟩).elim⟩

/-- A bounded chart domain with a superharmonic exhaustion off a compact
core satisfies boundary comparison. Different boundary points can be
controlled by the ordinary boundary data or by divergence of the exhaustion. -/
theorem bounded_chart_exhaustion_comparison {U K : Set ℂ} (op : IsOpen U)
    (bounded : IsBounded U) (core : IsCompact K) {f F : ℂ → ℝ}
    (fc : ContinuousOn f K) (edgeK : ∀ z∈K, z∉U → 0≤f z)
    (fs : ∀ z∈U, AnalyticAt ℝ f z ∧ (Δ f) z<0)
    (lower : ∃ B : ℝ, ∀ z∈U, B≤f z)
    (exhaust : ∀ z∈U, z∉K → 0≤F z ∧ AnalyticAt ℝ F z ∧ (Δ F) z≤0)
    (edge : ∀ z∈frontier U,
      (∀ ε>0, ∀ᶠ w in 𝓝[U] z, -ε≤f w) ∨ Tendsto F (𝓝[U] z) atTop) :
    ∀ z∈U, 0≤f z := by
  intro z zu
  by_contra! neg
  have nomin (x : ℂ) (xu : x∈U) : ¬IsLocalMin f x := fun min =>
    (fs x xu).2.not_ge (analytic_plane_laplacian_nonnegative_at_minimum (fs x xu).1 min)
  obtain ⟨w,wu,d,dn,wd,disj⟩ := strict_negative_sublevel_off_core op core fc edgeK nomin zu neg
  let D := {x∈U | f x<d}
  have od : IsOpen D := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (op.mem_nhds hx.1) ((fs _ hx.1).1.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx.2))
  have sub : D⊆U := fun _ h => h.1
  have reg (x : ℂ) (xd : x∈D) := exhaust x xd.1 (fun hx => xd.2.not_ge (disj _ hx))
  have fb := lower.choose_spec
  have comp (t : ℝ) (tp : 0<t) : ∀ x∈D, d≤f x+t*F x := by
    let g := (f + t • F) - fun _ => d
    have analytic (x : ℂ) (xd : x∈D) : AnalyticAt ℝ g x :=
      ((fs x xd.1).1.add (analyticAt_const.mul (reg x xd).2.1)).sub analyticAt_const
    have positive : ∀ x∈D, 0≤g x := by
      apply bounded_domain_no_minimum_nonneg od (bounded.subset sub) (fun x hx => (analytic x hx).continuousAt)
      · intro x xd mn
        have h := analytic_plane_laplacian_nonnegative_at_minimum (analytic x xd) mn
        dsimp only [g] at h
        have fx : ContDiffAt ℝ 2 f x := (fs x xd.1).1.contDiffAt
        have ax : ContDiffAt ℝ 2 F x := (reg x xd).2.1.contDiffAt
        have bx : ContDiffAt ℝ 2 (t • F) x := ax.const_smul t
        have cx : ContDiffAt ℝ 2 (f+t • F) x := fx.add bx
        have dc : ContDiffAt ℝ 2 (fun _ : ℂ => d) x := contDiffAt_const
        rw [cx.laplacian_sub dc,fx.laplacian_add bx,laplacian_smul t ax,laplacian_const] at h
        have nonpos := mul_nonpos_of_nonneg_of_nonpos tp.le (reg x xd).2.2
        simp only [Pi.zero_apply,sub_zero,smul_eq_mul] at h
        linarith [(fs x xd.1).2]
      · intro y bd ε ep
        by_cases yu : y∈U
        · have yd : d≤f y := le_of_not_gt fun low =>
            bd.2 (mem_interior_iff_mem_nhds.mpr (od.mem_nhds (show y∈D from ⟨yu,low⟩)))
          have near : ∀ᶠ x in 𝓝[D] y, d-ε<f x := mem_nhdsWithin_of_mem_nhds
            ((fs _ yu).1.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith : d-ε<f y)))
          filter_upwards [near,self_mem_nhdsWithin] with x hi xd
          change -ε≤f x+t*F x-d
          linarith [mul_nonneg tp.le (reg x xd).1]
        · have bu : y∈frontier U := ⟨closure_mono sub bd.1,fun inside => yu (interior_subset inside)⟩
          rcases edge y bu with data | inf
          · have near := (data ε ep).filter_mono (nhdsWithin_mono y sub)
            filter_upwards [near,self_mem_nhdsWithin] with x hi xd
            change -ε≤f x+t*F x-d
            linarith [mul_nonneg tp.le (reg x xd).1]
          · have near := ((Filter.tendsto_atTop.mp inf) ((d-lower.choose)/t)).filter_mono (nhdsWithin_mono y sub)
            filter_upwards [near,self_mem_nhdsWithin] with x hi xd
            have tt := (div_le_iff₀ tp).mp hi
            change -ε≤f x+t*F x-d
            linarith [fb x xd.1]
    intro x xd
    exact sub_nonneg.mp (positive _ xd)
  have dw : w∈D := ⟨wu,wd⟩
  let t := (d-f w)/(2*(F w+1))
  have den : 0<2*(F w+1) := by linarith [(reg w dw).1]
  have tp : 0<t := div_pos (sub_pos.mpr wd) den
  have id : t*(2*(F w+1))=d-f w := div_mul_cancel₀ _ den.ne'
  nlinarith [comp t tp w dw,mul_nonneg tp.le (reg w dw).1]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_chart_exhaustion_comparison
