import TwoAxisHelicoid.PaperEveryUnmarkedMinimalPuncturedTorusApproachesEveryPhysicalNormalEquatorArbitrarilyFarOut
import TwoAxisHelicoid.PaperStereographicGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

set_option maxHeartbeats 350000

/-- In any original filled chart, every prescribed normal equator is
approached cofinally by the true material normal of an unmarked torus. -/
theorem every_original_normal_equator_is_approached_cofinally_in_any_unmarked_filled_coordinate
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), ∀ n:E3, ‖n‖=1 → ∀δ>0,
      ∃ᶠ z in 𝓝[≠] (0:ℂ), |inner ℝ n (N (E.coord.symm z))|<δ := by
  let _:=S
  intro E n un δ dp
  obtain ⟨s,hs⟩:=raw
  have choose (k:ℕ):∃ q:M, (k:ℝ)<‖(q:E3)‖ ∧ |inner ℝ n (N (q:E3))|<δ := by
    obtain ⟨p,far,angle⟩:=every_unmarked_original_minimal_punctured_torus_has_arbitrarily_far_normals_near_each_equator s hs normal hS n un k δ dp
    exact ⟨⟨coordinateToEuclidean (s.position p),hs ▸ mem_range_self p⟩,far,angle⟩
  choose q far near using choose
  have escape:Tendsto q atTop (cocompact M) := by
    intro U hU
    obtain ⟨K,compact,out⟩:=mem_cocompact.mp hU
    obtain ⟨B,bound⟩:=(compact.image (continuous_subtype_val (p:=fun x:E3=>x∈M)).norm).bddAbove
    change ∀ᶠ k:ℕ in atTop, q k∈U
    filter_upwards [Filter.eventually_gt_atTop (⌈B⌉₊:ℕ)] with k hk
    apply out
    intro inside
    have b:‖(q k:E3)‖≤B:=bound (mem_image_of_mem (fun p:M=>‖(p:E3)‖) inside)
    have kB:B≤k:= (Nat.le_ceil _).trans (by exact_mod_cast hk.le)
    exact (far k).not_ge (b.trans kB)
  have src:E.coord.source∈cocompact M:=by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  intro eventual
  have miss : ∀ᶠ k:ℕ in atTop, ¬ |inner ℝ n (N (E.coord.symm (E.coord (q k)) :E3))|<δ :=
    (E.to_punctured_zero.comp escape).eventually eventual
  obtain ⟨k,hk,bad⟩:=((escape.eventually src).and miss).exists
  rw [E.coord.left_inv hk] at bad
  exact bad (near k)

/-- No spatial limit of the actual unit normal exists in the puncture
coordinate of an unmarked original embedded minimal punctured torus. -/
theorem no_genuine_unit_normal_limit_at_any_unmarked_original_filled_end
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), ∀ n:E3,
      ¬Tendsto (fun z=>N (E.coord.symm z:E3)) (𝓝[≠] (0:ℂ)) (𝓝 n) := by
  let _:=S
  intro E n tends
  have unit:‖n‖=1:=tendsto_nhds_unique tends.norm (tendsto_const_nhds.congr fun z=>(normal.unit _ (E.coord.symm z).property).symm)
  have eq:|inner ℝ n n|=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow,abs_one]
  have lim:Tendsto (fun z=>|inner ℝ n (N (E.coord.symm z:E3))|) (𝓝[≠] (0:ℂ)) (𝓝 1):=eq ▸ (tendsto_const_nhds.inner tends).abs
  have below:=every_original_normal_equator_is_approached_cofinally_in_any_unmarked_filled_coordinate raw normal hS E n unit (1/2) (by norm_num)
  obtain ⟨_,small,big⟩:=(below.and_eventually (lim.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)))).exists
  exact big.not_gt small

/-- The actual finite-valued Weierstrass Gauss quotient is essential on every
filled chart of an arbitrary original unmarked minimal punctured torus. No
meromorphic height, plane sections, or normal estimates are assumed. -/
theorem the_weierstrass_gauss_quotient_of_every_unmarked_original_filled_minimal_punctured_torus_is_essential
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      ¬MeromorphicAt (immersionGaussMap ((fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm)) 0 := by
  let _:=S
  let _:=hS.1
  intro E he
  let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
  let g:=immersionGaussMap Y
  let F:=fun z=>N (E.coord.symm z:E3)
  intro mer
  change MeromorphicAt g 0 at mer
  have target:E.coord.target∈𝓝[≠](0:ℂ):=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have same:∀ᶠ z in 𝓝[≠](0:ℂ),stereoGauss (F z)=g z:=
    (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈E.coord.target from target).mono (fun z hz=>(paper_maximal_chart_weierstrass raw hS normal.continuous normal.unit E.coord he z hz).2)
  have unit:‖e3‖=1:=by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [e3,norm_coord_sq];norm_num
  have often:∃ᶠ z in 𝓝[≠] (0:ℂ), (1:ℝ)/3≤‖g z‖ ∧ ‖g z‖≤3 := by
    apply ((every_original_normal_equator_is_approached_cofinally_in_any_unmarked_filled_coordinate raw normal hS E e3 unit (1/2) (by norm_num)).and_eventually same).mono
    rintro z ⟨angle,eq⟩
    rw [real_inner_comm,inner_e3] at angle
    change |(F z) 2|<1/2 at angle
    have nn:=normal.unit _ (E.coord.symm z).property
    have north:F z≠e3:=by intro h;rw [h] at angle;norm_num [e3,coordinateToEuclidean] at angle
    have sq:=stereoGauss_norm_sq nn north
    change ‖stereoGauss (F z)‖^2=(1+(F z) 2)/(1-(F z) 2) at sq
    rw [eq] at sq
    obtain ⟨lo,hi⟩:=abs_lt.mp angle
    have den:0<1-(F z) 2:=by linarith
    have l : (1:ℝ)/3≤‖g z‖^2 := sq ▸ (le_div_iff₀ den).mpr (by linarith)
    have h : ‖g z‖^2≤3 := sq ▸ (div_le_iff₀ den).mpr (by linarith)
    constructor <;> nlinarith [norm_nonneg (g z)]
  have nn:0 ≤ meromorphicOrderAt g 0:=by
    by_contra! neg
    have inf:=(tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg neg)).eventually_gt_atTop 3
    obtain ⟨_,both,big⟩:=(often.and_eventually inf).exists
    exact big.not_ge both.2
  obtain ⟨v,lim⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg mer nn
  have low:(1:ℝ)/3≤‖v‖:=isClosed_Ici.mem_of_frequently_of_tendsto (often.mono fun _ h=>h.1) lim.norm
  have nz:v≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) low)
  apply no_genuine_unit_normal_limit_at_any_unmarked_original_filled_end raw normal hS E (inverseStereoGauss v)
  apply (inverseStereoGauss_continuous.continuousAt.tendsto.comp lim).congr'
  filter_upwards [same,lim.eventually_ne nz] with z eq gn
  have north:F z≠e3:=by
    intro h
    apply gn
    rw [←eq,h]
    simp [stereoGauss,e3]
  change inverseStereoGauss (g z)=F z
  rw [←eq]
  exact inverseStereoGauss_stereoGauss (normal.unit _ (E.coord.symm z).property) north
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_normal_equator_is_approached_cofinally_in_any_unmarked_filled_coordinate
#print axioms TwoAxisHelicoid.Paper.no_genuine_unit_normal_limit_at_any_unmarked_original_filled_end
#print axioms TwoAxisHelicoid.Paper.the_weierstrass_gauss_quotient_of_every_unmarked_original_filled_minimal_punctured_torus_is_essential
