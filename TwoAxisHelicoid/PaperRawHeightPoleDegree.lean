import TwoAxisHelicoid.PaperRawHeightCompactification
import TwoAxisHelicoid.HelicoidHeightPoleDegree
import TwoAxisHelicoid.PuncturedHeightInverseExterior

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology Manifold ContDiff

private theorem high_height_eventually {M : Type*} [TopologicalSpace M]
    {h : M → ℝ} (cont : Continuous h) {P : M → Prop} (ev : ∀ᶠ x in cocompact M, P x) :
    ∃ B : ℝ, ∀ x, B<h x → P x := by
  obtain ⟨C,cC,sub⟩ := mem_cocompact.mp ev
  obtain ⟨B,bd⟩ := cC.exists_bound_of_continuousOn cont.continuousOn
  exact ⟨B,fun x hx => sub (fun cx => hx.not_ge ((le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using bd x cx)))⟩

/-- The height-coordinate degree on the compactified end is one if the sufficiently high
superlevel region at each height sits in one connected region above that height. -/
theorem pole_degree_one_of_connected_upper_tail {M : Type*} [TopologicalSpace M]
    (h : M → ℝ) (ch : Continuous h)
    (upper : ∀ b : ℝ, ∃ U : Set M, IsPreconnected U ∧ (∀ x ∈ U, b < h x) ∧
      ∃ b' : ℝ, ∀ x, b' < h x → x ∈ U)
    (E : PuncturedComplexEnd M) {H : ℂ → ℂ} (mer : MeromorphicAt H 0)
    {n : ℕ} (hn : 0 < n) (order : meromorphicOrderAt H 0 = ((-(n:ℤ):ℤ):WithTop ℤ))
    {b : ℝ} (height : ∀ᶠ z in 𝓝[≠] (0:ℂ), h (E.coord.symm z) = (H z).re+b) : n=1 := by
  by_contra hne
  have many : 1<n := by omega
  obtain ⟨f,k,af,ak,f0,k0,right,_,normal⟩ := meromorphic_pole_power_coordinate mer hn order
  let P := f ∘ E.coord
  have src : E.coord.source ∈ cocompact M := by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have ev : ∀ᶠ x in cocompact M, ContinuousAt P x ∧ h x=(((P x)^n)⁻¹).re+b := by
    filter_upwards [src,E.to_zero.eventually af.eventually_continuousAt,E.to_punctured_zero.eventually (height.and normal)]
      with x hx ca v
    refine ⟨ca.comp (E.coord.continuousAt hx),?_⟩
    have eq := v.1
    rw [E.coord.left_inv hx,v.2] at eq
    exact eq
  obtain ⟨D,good⟩ := high_height_eventually ch ev
  obtain ⟨U,conn,lower,B,includes⟩ := upper (max D b)
  have inU (x : M) (hx : x∈U) := good x ((le_max_left D b).trans_lt (lower x hx))
  have positive : ∀ z∈P '' U,0<(z^n).re := by
    rintro _ ⟨x,hx,rfl⟩
    have l : b<h x := (le_max_right D b).trans_lt (lower _ hx)
    rw [(inU _ hx).2] at l
    by_contra! neg
    have nn : (((P x)^n)⁻¹).re≤0 := by
      rw [Complex.inv_re]
      exact div_nonpos_of_nonpos_of_nonneg neg (normSq_nonneg _)
    linarith
  have inj := pow_injective_on_connected_right_half_plane hn
    (conn.image P (fun x hx => (inU x hx).1.continuousWithinAt)) positive
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℂ))
  have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨kt,?_⟩
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
    exact fun zero => nz (eq.symm.trans ((congrArg f zero).trans f0))
  let x := fun w => E.coord.symm (k w)
  have lift : ∀ᶠ w in 𝓝[≠] (0:ℂ), P (x w)=w ∧ h (x w)=((w^n)⁻¹).re+b := by
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,kp.eventually (height.and normal),
      kt.eventually (ball_mem_nhds (0:ℂ) E.radius_pos),kp.eventually self_mem_nhdsWithin] with w inv eq small nz
    have mem := E.mem_target_of_ball_ne small nz
    refine ⟨(congrArg f (E.coord.right_inv mem)).trans inv,?_⟩
    exact eq.1.trans (by rw [eq.2,inv])
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhdsWithin_iff.mp lift
  obtain ⟨z,w,ne,zp,zd,wp,wd,pow,high⟩ := distinct_small_equal_positive_power many hδ (B-b)
  have get (v : ℂ) (pos : 0<‖v‖) (small : ‖v‖<δ) (large : B-b<((v^n)⁻¹).re) : v∈P '' U := by
    have d := near (show v∈ball (0:ℂ) δ ∩ {0}ᶜ from ⟨by rwa [mem_ball,dist_zero_right],norm_pos_iff.mp pos⟩)
    refine ⟨x v,includes _ ?_,d.1⟩
    rw [d.2]
    linarith
  exact ne (inj (get z zp zd high) (get w wp wd (pow ▸ high)) pow)


/-- On the raw complex torus end, norm escape and connectedness of its high spatial
superlevels suffice to derive compactification, the simple pole of the complex height, and
the actual double pole of its differential. -/
theorem raw_height_compactification_and_double_pole
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (W : M → ℂ)
    (hol : ∀ᶠ x in cocompact M, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω W x)
    (escape : Tendsto (fun x => ‖W x‖) (cocompact M) atTop)
    (h : M → ℝ) (ch : Continuous h) {b : ℝ}
    (actualHeight : ∀ᶠ x in cocompact M, h x = (W x).re + b)
    (upper : ∀ c : ℝ, ∃ U : Set M, IsPreconnected U ∧ (∀ x ∈ U, c < h x) ∧
      ∃ c' : ℝ, ∀ x, c' < h x → x ∈ U) :
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      let H := W ∘ E.coord.symm
      MeromorphicAt H 0 ∧ meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) ∧
        MeromorphicAt (deriv H) 0 ∧ meromorphicOrderAt (deriv H) 0 = ((-2:ℤ):WithTop ℤ) := by
  obtain ⟨E, hE⟩ := punctured_torus_conformal_puncture_of_escaping_holomorphic_function L top W hol escape
  let H := W ∘ E.coord.symm
  have ht : E.coord.target ∈ 𝓝[≠] (0 : ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have hhol : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H z := by
    filter_upwards [ht, E.from_zero.eventually hol] with z hz hW
    exact (contMDiffAt_iff_contDiffAt.mp (hW.comp z (contMDiffAt_symm_of_mem_maximalAtlas hE hz))).differentiableAt (by simp)
  obtain ⟨hm, hn, _⟩ := escaping_holomorphic_puncture_pole hhol (escape.comp E.from_zero)
  obtain ⟨m, hmo⟩ := WithTop.ne_top_iff_exists.mp hn.ne_top
  have hmneg : m < 0 := WithTop.coe_lt_coe.mp (by rw [hmo, WithTop.coe_zero]; exact hn)
  have hsimple : meromorphicOrderAt H 0 = ((-1 : ℤ) : WithTop ℤ) := by
    cases m with
    | ofNat j => exact ((Int.natCast_nonneg j).not_gt hmneg).elim
    | negSucc j =>
      have ho : meromorphicOrderAt H 0 = ((-(j.succ:ℤ):ℤ):WithTop ℤ) := hmo.symm
      have heq := pole_degree_one_of_connected_upper_tail h ch upper E hm (Nat.succ_pos j) ho
        (E.from_zero.eventually actualHeight)
      have hj : j = 0 := Nat.succ.inj heq
      subst j
      exact hmo.symm
  exact ⟨E, hE, hm, hsimple, hm.deriv, meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
    (n := (-1:ℤ)) (by norm_num) hsimple⟩

end TwoAxisHelicoid.Paper
