import TwoAxisHelicoid.PaperParabolicLiouville

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function InnerProductSpace Matrix
open scoped Topology ContDiff Manifold Classical RealInnerProductSpace

private theorem harmonicAt_reflected_leaf_coordinate {f : ℂ → ℝ} {z₀ : ℂ} (hf : HarmonicAt f (star z₀)) :
    HarmonicAt (fun z => f (star z)) z₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) (star z₀) hf
  obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := f) (z := star z₀) (R := r) (fun _ hw => hsub hw)
  let G : ℂ → ℂ := fun z => star (F (star z))
  have hG_diff : DifferentiableOn ℂ G (ball z₀ r) := by
    intro z hz
    have hsz : star z ∈ ball (star z₀) r := by
      rw [mem_ball, dist_eq_norm, ← star_sub, norm_star]
      simpa [dist_eq_norm] using mem_ball.mp hz
    have hdF : HasDerivAt F (deriv F (star z)) (star z) := (hF_an (star z) hsz).differentiableAt.hasDerivAt
    have hlo : (fun w => F (star z + w) - F (star z) - w • deriv F (star z)) =o[𝓝 0] id :=
      hasDerivAt_iff_isLittleO_nhds_zero.mp hdF
    have hlo_conj : (fun w : ℂ => G (z + w) - G z - w • star (deriv F (star z))) =o[𝓝 0] id := by
      have htend : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
        have h1 : ContinuousAt (star : ℂ → ℂ) 0 := Complex.conjCLE.continuous.continuousAt
        simpa [ContinuousAt] using h1
      have hcomp := hlo.comp_tendsto htend
      refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
      filter_upwards [hcomp.bound hc] with w hw
      have h1 : G (z + w) - G z - w • star (deriv F (star z)) =
          star (F (star z + star w) - F (star z) - star w • deriv F (star z)) := by
        simp only [G, star_add, smul_eq_mul, star_sub, star_mul, star_star]; ring
      rw [h1, norm_star]
      simpa only [Function.comp_def, id_eq, norm_star] using hw
    exact (hasDerivAt_iff_isLittleO_nhds_zero.mpr hlo_conj).differentiableAt.differentiableWithinAt
  have hG_an : AnalyticAt ℂ G z₀ := (hG_diff.analyticOnNhd isOpen_ball) z₀ (mem_ball_self hr)
  refine (harmonicAt_congr_nhds ?_).mp hG_an.harmonicAt_re
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  have hsz : star z ∈ ball (star z₀) r := by
    rw [mem_ball, dist_eq_norm, ← star_sub, norm_star]
    simpa [dist_eq_norm] using mem_ball.mp hz
  change (star (F (star z))).re = f (star z)
  rw [Complex.star_def, Complex.conj_re]
  exact hF_re hsz


/-- Every real linear coordinate of the physical immersion has a harmonic
germ for the genuine complex atlas on the oriented leaf component. -/
theorem BlowdownRegularAtlas.oriented_leaf_height_has_harmonic_germ
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) (m:Fin 3→ℝ) :
    letI := LeafOrientedComponent.topology A reg
    letI := LeafOrientedComponent.chartedSpace A reg
    ∀ q:LeafOrientedComponent A reg,
      SurfaceHarmonicGerm (fun w:LeafOrientedComponent A reg => m ⬝ᵥ IntrinsicBlowdownLeaf.cartesian A w.1.point) q := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  intro q
  obtain ⟨e₀, he₀, σ, hceq⟩ := chart_mem_atlas ℂ q.1
  let c := chartAt ℂ q.1
  have hceq' : c = leafOrientedChart A reg e₀ he₀ σ := hceq
  have hqs : q.1 ∈ c.source := mem_chart_source ℂ q.1
  have hqt : c q.1 ∈ c.target := c.map_source hqs
  let z₀ := c q.1
  let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
  have hfz : flip.symm z₀ ∈ e₀.target := by
    have hpt' : z₀ ∈ (leafOrientedChart A reg e₀ he₀ σ).target := hceq' ▸ hqt
    cases σ <;> exact hpt'
  obtain ⟨hharm_e, _, _⟩ := (A.intrinsicLeaf_chart_geometry reg e₀ he₀).2 (flip.symm z₀) hfz
  have hcoord_harm : ∀ j : Fin 3, HarmonicAt (fun z => Y (e₀.symm (flip.symm z)) j) z₀ := fun j => by
    cases σ
    · exact harmonicAt_reflected_leaf_coordinate (hharm_e j)
    · exact hharm_e j
  have hdot_harm : HarmonicAt (fun z => ∑ j : Fin 3, m j * Y (e₀.symm (flip.symm z)) j) z₀ := by
    have hterm : ∀ j : Fin 3, HarmonicAt (fun z => m j * Y (e₀.symm (flip.symm z)) j) z₀ := fun j =>
      (hcoord_harm j).const_smul (c := m j)
    have hsum : ∀ (s : Finset (Fin 3)), HarmonicAt (fun z => ∑ j ∈ s, m j * Y (e₀.symm (flip.symm z)) j) z₀ := by
      intro s; refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s' ha ih
        have heq : (fun z => ∑ j ∈ insert a s', m j * Y (e₀.symm (flip.symm z)) j) =
            fun z => m a * Y (e₀.symm (flip.symm z)) a + ∑ j ∈ s', m j * Y (e₀.symm (flip.symm z)) j := by
          ext z; exact Finset.sum_insert ha
        rw [heq]; exact (hterm a).add ih
    exact hsum Finset.univ
  obtain ⟨r_h, hr_h, hsub_h⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) z₀ hdot_harm
  obtain ⟨H, hH_an, hH_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := fun z => ∑ j : Fin 3, m j * Y (e₀.symm (flip.symm z)) j) (z := z₀) (R := r_h) (fun _ hw => hsub_h hw)
  have hc_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun r : LeafOrientedComponent A reg => c r.1) q :=
    (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q.1)) hqs).comp q
      (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := LeafOrientedComponent.asOpen A reg)).contMDiffAt
  refine ⟨fun r => H (c r.1), (hH_an z₀ (mem_ball_self hr_h)).contDiffAt.contMDiffAt.comp q hc_hol, ?_⟩
  filter_upwards [hc_hol.continuousAt.eventually (ball_mem_nhds z₀ hr_h),
    (c.open_source.preimage continuous_subtype_val).mem_nhds hqs] with r hrb hrs
  have hre := hH_re hrb
  have hpt_eq : r.1.point = e₀.symm (flip.symm (c r.1)) := by
    have hrs' : r.1 ∈ (leafOrientedChart A reg e₀ he₀ σ).source := hceq' ▸ hrs
    have he0s : r.1.point ∈ e₀.source := hrs'.1
    have hval : c r.1 = flip (e₀ r.1.point) := by rw [hceq']; cases σ <;> rfl
    rw [hval, flip.symm_apply_apply, e₀.left_inv he0s]
  have hre' : (H (c r.1)).re = ∑ j : Fin 3, m j * Y (e₀.symm (flip.symm (c r.1))) j := hre
  show m ⬝ᵥ Y r.1.point = (H (c r.1)).re
  rw [hre', hpt_eq]; rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.oriented_leaf_height_has_harmonic_germ
