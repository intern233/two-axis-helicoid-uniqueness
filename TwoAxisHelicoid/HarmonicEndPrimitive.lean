import TwoAxisHelicoid.AdditivePrimitiveEnd
import TwoAxisHelicoid.SurfaceHarmonicComparison
import TwoAxisHelicoid.HomogeneousHarmonicPlaneProfile

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric InnerProductSpace
open scoped Topology Manifold ContDiff

private theorem locally_constant_difference_of_equal_real_parts {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] {F G : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F x) (hg : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G x)
    (re : ∀ᶠ y in 𝓝 x, (F y).re=(G y).re) :
    ∀ᶠ y in 𝓝 x, F y-G y=F x-G x := by
  let e := chartAt ℂ x
  have xs : x∈e.source := mem_chart_source ℂ x
  have chart := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) x
  have back : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv xs] using (e.symm.continuousAt (e.map_source xs)).tendsto
  let J := fun z => F (e.symm z)-G (e.symm z)
  have hs : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun y => F y-G y) (e.symm (e x)) := by
    rw [e.left_inv xs]; exact hf.sub hg
  have an : AnalyticAt ℂ J (e x) :=
    (hs.comp (e x) (contMDiffAt_symm_of_mem_maximalAtlas chart (e.map_source xs))).contDiffAt.analyticAt
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (an.eventually_analyticAt.and (back.eventually re))
  have aa : AnalyticOnNhd ℂ J (ball (e x) r) := fun _ hz => (sub hz).1
  have rz (z : ℂ) (hz : z∈ball (e x) r) : (J z).re=0 := by
    change (F (e.symm z)-G (e.symm z)).re=0
    rw [Complex.sub_re,(sub hz).2,sub_self]
  obtain ⟨k,hk⟩ := aa.eq_const_of_re_eq_const rz isOpen_ball (isConnected_ball rp)
  filter_upwards [e.open_source.mem_nhds xs,(e.continuousAt xs).eventually (ball_mem_nhds _ rp)] with y ys yb
  simpa only [J,e.left_inv ys,e.left_inv xs] using (hk _ yb).trans (hk _ (mem_ball_self rp)).symm

/-- A globally harmonic scalar on any marked once-punctured Riemann torus admits
a single-valued holomorphic function with that scalar as its actual real part on
the complement of a compact set. The marking is only a homeomorphism. -/
theorem harmonic_real_part_on_punctured_torus_end {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (h : M → ℝ)
    (harm : ∀ i : M, ∀ z∈(chartAt ℂ i).target, HarmonicAt (h ∘ (chartAt ℂ i).symm) z) :
    ∃ K : Set M, IsCompact K ∧ IsOpen Kᶜ ∧ ∃ Z : M → ℂ, ∀ x∉K,
      (Z x).re=h x ∧ ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z x := by
  classical
  let e := fun i : M => chartAt ℂ i
  have disk (i : M) : ∃ r : ℝ, 0<r ∧ ball (e i i) r⊆(e i).target :=
    Metric.mem_nhds_iff.mp ((e i).open_target.mem_nhds ((e i).map_source (mem_chart_source ℂ i)))
  choose r rp inside using disk
  choose G an re using fun i : M =>
    (show HarmonicOnNhd (h ∘ (e i).symm) (ball (e i i) (r i)) from fun z hz => harm i z (inside i hz)).exists_analyticOnNhd_ball_re_eq
  let U (i : M) := (e i).source∩e i ⁻¹' ball (e i i) (r i)
  have uop (i : M) : IsOpen (U i) := (e i).isOpen_inter_preimage isOpen_ball
  have self (i : M) : i∈U i := ⟨mem_chart_source ℂ i,mem_ball_self (rp i)⟩
  let f (i : M) := G i ∘ e i
  have hol (i x : M) (hx : x∈U i) : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (f i) x :=
    (an i _ hx.2).contDiffAt.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ,ℂ)) i) hx.1)
  have realp (i x : M) (hx : x∈U i) : (f i x).re=h x :=
    (re i hx.2).trans (congrArg h ((e i).left_inv hx.1))
  have overlap (i j x : M) (hx : x∈U i∩U j) :
      ∀ᶠ y in 𝓝 x, f i y-f j y=f i x-f j x := by
    apply locally_constant_difference_of_equal_real_parts (hol i x hx.1) (hol j x hx.2)
    filter_upwards [((uop i).inter (uop j)).mem_nhds hx] with y hy using
      (realp i y hy.1).trans (realp j y hy.2).symm
  obtain ⟨F,hF⟩ := marked_end_glue_local_primitives L (fun i => top.symm ⁻¹' U i)
    (fun i => (uop i).preimage top.symm.continuous) top.symm (fun x => self _)
    (fun i => f i ∘ top.symm) (fun i j x hx => top.symm.continuous.continuousAt.eventually (overlap i j _ hx))
  let C := puncturedGeneratorCore L
  let K := top ⁻¹' C
  have kc : IsCompact K := top.isCompact_preimage.mpr (puncturedGeneratorCore_isCompact L)
  have ko : IsOpen Kᶜ := (puncturedGeneratorCore_isCompact L).isClosed.isOpen_compl.preimage top.continuous
  let W := Cᶜ
  let Z (x : M) : ℂ := if hx : top x∈W then ⟨h x,(F ⟨top x,hx⟩).im⟩ else 0
  refine ⟨K,kc,ko,Z,fun x hx => ?_⟩
  have xw : top x∈W := hx
  let wx : W := ⟨top x,xw⟩
  let incl (y : M) : W := if hy : top y∈W then ⟨top y,hy⟩ else wx
  have incl_x : incl x=wx := dite_eq_left xw
  have eventual : ∀ᶠ y in 𝓝 x, top y∈W := ko.mem_nhds hx
  have cg : ContinuousAt incl x := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply top.continuous.continuousAt.congr_of_eventuallyEq
    filter_upwards [eventual] with y hy
    change (incl y).1=top y
    simp [incl,hy]
  have germ := cg.eventually (show ∀ᶠ w in 𝓝 (incl x),
      F w-(f x ∘ top.symm) w.1=F (incl x)-(f x ∘ top.symm) (incl x).1 by
    apply hF x (incl x)
    simpa [incl_x,wx] using self x)
  let a := (F wx -f x x).im
  have eq : Z =ᶠ[𝓝 x] fun y => f x y+⟨0,a⟩ := by
    filter_upwards [eventual,germ,(uop x).mem_nhds (self x)] with y hy hg yu
    rw [incl_x] at hg
    simp [incl,hy,wx] at hg
    have ig := congrArg Complex.im hg
    apply Complex.ext
    · simpa [Z,hy,Complex.add_re] using (realp x y yu).symm
    · simp only [Z,dite_eq_left hy,Complex.add_im,a,Complex.sub_im]
      simp only [Complex.sub_im] at ig
      change (F ⟨top y,hy⟩).im - (f x y).im = (F wx).im - (f x x).im at ig
      linarith
  constructor
  · simp [Z,xw]
  · exact ((hol x x (self x)).add (contMDiffAt_const (c:= (⟨0,a⟩:ℂ)))).congr_of_eventuallyEq eq

end TwoAxisHelicoid.Paper
