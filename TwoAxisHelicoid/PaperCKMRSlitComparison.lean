import TwoAxisHelicoid.PaperCKMRSlitBarrier
import TwoAxisHelicoid.LocalMinimumLaplacian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff

/-- Boundary comparison for continuous functions with no interior local
minimum. It also applies with diverging boundary values. -/
theorem bounded_domain_no_minimum_nonneg {U : Set ℂ} (op : IsOpen U) (bounded : IsBounded U)
    {f : ℂ → ℝ} (cont : ∀ z∈U, ContinuousAt f z) (nomin : ∀ z∈U, ¬IsLocalMin f z)
    (edge : ∀ z∈frontier U, ∀ d : ℝ, 0<d → ∀ᶠ w in 𝓝[U] z, -d≤f w) :
    ∀ z∈U, 0≤f z := by
  intro z hz
  by_contra! neg
  let d := -f z/2
  have dp : 0<d := by dsimp [d]; linarith
  let B := {w | w∈U ∧ f w≤ -d}
  have sub : B⊆U := fun _ h => h.1
  have compact := (bounded.subset sub).isCompact_closure
  have inside : closure B⊆U := by
    intro x hx
    by_contra out
    have frontier : x∈frontier U := ⟨closure_mono sub hx,fun m => out (interior_subset m)⟩
    have near := (edge x frontier (d/2) (half_pos dp)).filter_mono (nhdsWithin_mono x sub)
    have : NeBot (𝓝[B] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    obtain ⟨w,hw,ineq⟩ := ((show ∀ᶠ w in 𝓝[B] x,w∈B from self_mem_nhdsWithin).and near).exists
    have low : f w≤ -d := hw.2
    linarith
  have zb : z∈closure B := subset_closure (show z∈B from ⟨hz,by dsimp [d]; linarith⟩)
  obtain ⟨x,hx,mn⟩ := compact.exists_isMinOn ⟨z,zb⟩ (fun w hw => (cont w (inside hw)).continuousWithinAt)
  have lt : f x< -d := lt_of_le_of_lt (mn zb) (by dsimp [d];linarith)
  apply nomin x (inside hx)
  filter_upwards [op.mem_nhds (inside hx),(cont x (inside hx)).preimage_mem_nhds (Iio_mem_nhds lt)] with w wu low
  exact mn (subset_closure (show w∈B from ⟨wu,low.le⟩))

/-- A superharmonic exhaustion on an actual sheet rules out finite
endpoints of its open height-coordinate image when the image has interval
vertical sections. The radius can depend on the putative boundary point. -/
theorem proper_superharmonic_slit_excludes_frontier {U : Set ℂ} (op : IsOpen U) {q : ℂ}
    (vertical : IsPreconnected {t : ℝ | (⟨q.re,t⟩:ℂ)∈U}) {r : ℝ} (rp : 0<r) (F : ℂ → ℝ)
    (lower : ∀ z∈U, z∈ball q r → 0≤F z)
    (smooth : ∀ z∈U, z∈ball q r → AnalyticAt ℝ F z ∧ (Δ F) z<0)
    (diverge : ∀ z∈ball q r, z∉U → Tendsto F (𝓝[U] z) atTop) : q∉frontier U := by
  intro bd
  have miss : q∉U := fun h => bd.2 (mem_interior_iff_mem_nhds.mpr (op.mem_nhds h))
  obtain ⟨e,unit,slit⟩ := interval_section_avoids_ray miss vertical
  let b := fun z => slitHeightRoot (e*(z-q))
  let c := (r/2)^(1/4:ℝ)/2
  have cp : 0<c := by dsimp [c]; positivity
  have harm (z : ℂ) (hz : z∈U) : HarmonicAt b z := slit_height_root_harmonic (slit z hz)
  have blow (z : ℂ) : ‖z-q‖^(1/4:ℝ)/2≤b z := by
    simpa only [b,norm_mul,unit,one_mul] using slit_height_root_lower (e*(z-q))
  have bp (z : ℂ) : 0≤b z := (by positivity : 0≤‖z-q‖^(1/4:ℝ)/2).trans (blow z)
  let V := U ∩ ball q r
  have ov : IsOpen V := op.inter isOpen_ball
  have compare (t : ℝ) (ht : 0<t) : ∀ z∈V, c≤t*F z+b z := by
    let g := (t • F + b) - fun _ => c
    have regular (z : ℂ) (hz : z∈V) : AnalyticAt ℝ g z :=
      ((analyticAt_const.mul (smooth z hz.1 hz.2).1).add (_root_.HarmonicAt.analyticAt (harm z hz.1))).sub analyticAt_const
    have nonneg : ∀ z∈V,0≤g z := by
      apply bounded_domain_no_minimum_nonneg ov (isBounded_ball.subset inter_subset_right)
        (fun z hz => (regular z hz).continuousAt)
      · intro z hz minimum
        have a : ContDiffAt ℝ 2 F z := (smooth z hz.1 hz.2).1.contDiffAt
        have h := (harm z hz.1).1
        have Δf := analytic_plane_laplacian_nonnegative_at_minimum (regular z hz) minimum
        dsimp only [g] at Δf
        have u : ContDiffAt ℝ 2 (t • F) z := a.const_smul t
        have v : ContDiffAt ℝ 2 (t • F + b) z := u.add h
        have k : ContDiffAt ℝ 2 (fun _ : ℂ => c) z := contDiffAt_const
        rw [v.laplacian_sub k,u.laplacian_add h,
          laplacian_smul t a,(harm z hz.1).2.self_of_nhds,laplacian_const] at Δf
        have neg := mul_neg_of_pos_of_neg ht (smooth z hz.1 hz.2).2
        exact neg.not_ge (by simpa using Δf)
      · intro z frontier d dp
        have cl : z∈closedBall q r := (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall) frontier.1
        by_cases inner : z∈ball q r
        · have outside : z∉U := fun zu => frontier.2 (mem_interior_iff_mem_nhds.mpr (ov.mem_nhds ⟨zu,inner⟩))
          have tF : ∀ᶠ w in 𝓝[V] z, c/t≤F w := ((Filter.tendsto_atTop.mp (diverge z inner outside)) (c/t)).filter_mono (nhdsWithin_mono z inter_subset_left)
          filter_upwards [tF] with w high
          change -d≤t*F w+b w-c
          have cc := (div_le_iff₀ ht).mp high
          nlinarith [bp w]
        · have radius : dist z q=r := le_antisymm cl (le_of_not_gt inner)
          have gap : r/2<dist z q := by rw [radius]; exact half_lt_self rp
          have near : ∀ᶠ w in 𝓝[V] z, r/2<dist w q := mem_nhdsWithin_of_mem_nhds
            ((continuous_id.dist continuous_const).continuousAt.preimage_mem_nhds (Ioi_mem_nhds gap))
          filter_upwards [near,self_mem_nhdsWithin] with w high wv
          have low : c≤b w := (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (half_pos rp).le (show r/2≤‖w-q‖ by simpa only [dist_eq_norm] using high.le) (by norm_num)) (by norm_num : 0≤(2:ℝ))).trans (blow w)
          change -d≤t*F w+b w-c
          linarith [mul_nonneg ht.le (lower w wv.1 wv.2)]
    intro z hz
    exact sub_nonneg.mp (nonneg z hz)
  obtain ⟨z,⟨zu,zr⟩,low⟩ := (((mem_closure_iff_frequently.mp bd.1).and_eventually (ball_mem_nhds q rp)).and_eventually
    ((slit_height_root_tends_zero (e:=e) (q:=q)).eventually_lt_const cp)).exists
  let t := (c-b z)/(2*(F z+1))
  have den : 0<2*(F z+1) := by linarith [lower z zu zr]
  have ht : 0<t := div_pos (sub_pos.mpr low) den
  have upper := compare t ht z ⟨zu,zr⟩
  have eq : t*(2*(F z+1))=c-b z := div_mul_cancel₀ _ den.ne'
  nlinarith [mul_nonneg ht.le (lower z zu zr)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_superharmonic_slit_excludes_frontier
