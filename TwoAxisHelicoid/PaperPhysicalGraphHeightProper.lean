import TwoAxisHelicoid.PaperPhysicalEnergyBoundaryDecay
import TwoAxisHelicoid.PaperSheetReciprocalDistortion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Metric Complex Bornology
open scoped Topology

/-- The reciprocal of the translated sheet coordinate is locally open at
every point away from its center. -/
private theorem reciprocal_open_filter {W : ℂ → ℂ} {a z : ℂ} (nz : W z - a ≠ 0)
    (op : 𝓝 (W z) ≤ Filter.map W (𝓝 z)) :
    𝓝 ((W z-a)⁻¹) ≤ Filter.map (fun q => (W q-a)⁻¹) (𝓝 z) := by
  let T := fun v : ℂ => (v-a)⁻¹
  let H := fun y : ℂ => y⁻¹+a
  have cont : ContinuousAt H (T (W z)) := (continuousAt_inv₀ (inv_ne_zero nz)).add continuousAt_const
  have he : H (T (W z)) = W z := by simp [H,T]
  have ht : Tendsto H (𝓝 (T (W z))) (𝓝 (W z)) := by
    have h₀ := cont.tendsto
    rwa [he] at h₀
  have iden : T ∘ H = id := by funext x; simp [T,H]
  have incl := Filter.map_mono (m:=T) ht
  rw [Filter.map_map,iden,Filter.map_id] at incl
  have both := incl.trans (Filter.map_mono (m:=T) op)
  rw [Filter.map_map] at both
  exact both

/-- The actual height coordinate on an exterior graph sheet is proper once
it is injective and locally open, has bounded real distortion, and the seam
escapes in height. No complex analyticity in the projected sheet parameter
is required, and a disk omitted by the far sheet is constructed internally. -/
theorem physical_height_proper_on_graph_half_plane {W : ℂ → ℂ} {R K : ℝ}
    (sm : ∀ z ∈ halfRectTail R, ContDiffAt ℝ 1 W z) (inj : InjOn W (halfRectTail R))
    (op : ∀ z : ℂ, 0 < z.re → R < halfRectRadius z → 𝓝 (W z) ≤ Filter.map W (𝓝 z))
    (distortion : ∀ z ∈ halfRectTail R, ‖fderiv ℝ W z‖ ^ 2 ≤ K * |(fderiv ℝ W z).det|)
    (edge : ∀ L : ℝ, ∃ T : ℝ, ∀ t : ℝ, T < |t| → L ≤ |(W (⟨0,t⟩ : ℂ)).re|) :
    ∀ L : ℝ, ∃ S : ℝ, ∀ z : ℂ, 0 ≤ z.re → S < ‖z‖ → L ≤ ‖W z‖ := by
  let p : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have px : 0 < p.re := by change 0 < max R 0 + 1; linarith [le_max_right R 0]
  have pr : R < halfRectRadius p := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    change R < max R 0 + 1
    linarith [le_max_left R 0]
  let A := halfRectRadius p + 1
  let V := {z : ℂ | z ∈ halfRectTail R ∧ halfRectRadius z < A}
  have vn : V ∈ 𝓝 p := by
    filter_upwards [(continuous_re.continuousAt (x:=p)).tendsto.eventually (Ioi_mem_nhds px),
      (halfRectRadius_continuous.continuousAt (x:=p)).tendsto.eventually (Ioi_mem_nhds pr),
      (halfRectRadius_continuous.continuousAt (x:=p)).tendsto.eventually (Iio_mem_nhds (by dsimp [A]; linarith : halfRectRadius p < A))]
      with z hx hr ha
    exact ⟨⟨hx.le,hr⟩,ha⟩
  obtain ⟨δ,dp,miss⟩ := injective_sheet_omits_disk inj (fun _ hz => hz.1 : V ⊆ halfRectTail R) vn (op p px pr)
  have ra : R < A := by dsimp [A]; linarith
  have sub : halfRectTail A ⊆ halfRectTail R := fun z hz => ⟨hz.1,ra.trans hz.2⟩
  have sep {z : ℂ} (hz : z ∈ halfRectTail A) : δ ≤ ‖W z - W p‖ :=
    miss z (sub hz) (fun v => hz.2.not_gt v.2)
  have nz {z : ℂ} (hz : z ∈ halfRectTail A) : W z - W p ≠ 0 := norm_pos_iff.mp (dp.trans_le (sep hz))
  let f := fun z => (W z - W p)⁻¹
  have sf (z : ℂ) (hz : z ∈ halfRectTail A) : ContDiffAt ℝ 1 f z :=
    ((sm z (sub hz)).sub contDiffAt_const).inv (nz hz)
  have inf : InjOn f (halfRectTail A) := by
    intro x hx y hy eq
    apply inj (sub hx) (sub hy)
    exact sub_left_inj.mp (inv_injective eq)
  have bf : IsBounded (f '' halfRectTail A) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨δ⁻¹,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    simpa only [f,norm_inv] using inv_anti₀ dp (sep hz)
  have df (z : ℂ) (hz : z ∈ halfRectTail A) : ‖fderiv ℝ f z‖ ^ 2 ≤ K * |(fderiv ℝ f z).det| :=
    holomorphic_postcomp_real_distortion (W:=W) (F:=fun u : ℂ => (u-W p)⁻¹) ((sm z (sub hz)).differentiableAt (by decide))
      (((differentiableAt_id.sub_const (W p)).inv (nz hz) : DifferentiableAt ℂ (fun u : ℂ => (u-W p)⁻¹) (W z)))
      (distortion z (sub hz))
  have energy := bounded_injective_real_energy (halfRectTail_measurable A)
    (fun z hz => (sf z hz).differentiableAt (by decide)) inf bf df
  have o (z : ℂ) (hx : 0 < z.re) (hr : A < halfRectRadius z) :
      𝓝 (f z) ≤ Filter.map f (𝓝 z) := reciprocal_open_filter (nz ⟨hx.le,hr⟩) (op z hx (ra.trans hr))
  have fe (ε : ℝ) (ep : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T < |t| → ‖f (⟨0,t⟩ : ℂ)‖ < ε := by
    obtain ⟨T,et⟩ := edge (‖W p‖ + (ε/2)⁻¹)
    refine ⟨T,?_⟩
    intro t ht
    let z : ℂ := ⟨0,t⟩
    have d := norm_sub_norm_le (W z) (W p)
    have u := (et t ht).trans (Complex.abs_re_le_norm _)
    have lim : (ε/2)⁻¹ ≤ ‖W z-W p‖ := by change _ ≤ ‖W z‖ at u; linarith
    have small := inv_anti₀ (inv_pos.mpr (half_pos ep)) lim
    apply lt_of_le_of_lt _ (half_lt_self ep)
    simpa [f,z] using small
  intro L
  let B := max L 0 + ‖W p‖ + 1
  have bp : 0 < B := by dsimp [B]; positivity
  obtain ⟨S,hS⟩ := half_plane_energy_boundary_decay sf energy o fe B⁻¹ (inv_pos.mpr bp)
  refine ⟨2 * max A S,?_⟩
  intro z xp zp
  have n := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg xp] at n
  have hr : max A S < halfRectRadius z := by
    linarith [show z.re ≤ halfRectRadius z from le_max_left _ _,show |z.im| ≤ halfRectRadius z from le_max_right _ _]
  have hA := (le_max_left A S).trans_lt hr
  have val : ‖W z - W p‖⁻¹ ≤ B⁻¹ := by simpa [f] using (hS z xp ((le_max_right A S).trans_lt hr)).le
  have lower : B ≤ ‖W z - W p‖ := by simpa using inv_anti₀ (inv_pos.mpr (dp.trans_le (sep ⟨xp,hA⟩))) val
  have tri := norm_sub_le (W z) (W p)
  dsimp [B] at lower
  linarith [le_max_left L 0]

end TwoAxisHelicoid.Paper
