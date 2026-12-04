import TwoAxisHelicoid.PaperSingleHorizontalGaussBound
import TwoAxisHelicoid.PaperSparseTransverseGrowth
import TwoAxisHelicoid.PaperQualitativeEndCompactModel
import TwoAxisHelicoid.MeasuredDoublePolePrimitives

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- Exponential finite-order growth of just the first Euclidean coordinate
along arbitrarily small circles of the actual conformal chart implies the
required Gauss conclusion. No control in the intervening annuli or on the
second coordinate is imposed, and no Gauss meromorphicity is assumed. -/
theorem raw_double_gauss_pole_of_sparse_horizontal_circles {M : Set E3}
    (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      let Y := (fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm
      MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
      meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
      ∀ (n : ℕ) (C : ℝ), 0<C →
      (∀ ε : ℝ, 0<ε → ∃ r : ℝ, 0<r ∧ r<ε ∧ ∀ z : ℂ, ‖z‖=r → |Y z 0| ≤ Real.exp (C/r^n)) →
      MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
        meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ) := by
  let _ := S
  let _ := hS.1
  intro E he Y hm ho n C cp sample
  obtain ⟨_,_,_,null,P,measure⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  have holP : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (P 0) z := by
    obtain ⟨r,rp,near⟩ := Metric.mem_nhdsWithin_iff.mp (measure 0)
    let V := ball (0:ℂ) r ∩ {0}ᶜ
    have op : IsOpen V := isOpen_ball.inter isOpen_compl_singleton
    have dif : DifferentiableOn ℂ (P 0) V := fun z hz => (near hz).2.differentiableAt.differentiableWithinAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp), self_mem_nhdsWithin] with z h k
    exact dif.analyticAt (op.mem_nhds ⟨h,k⟩)
  obtain ⟨mH,oH⟩ := primitive_simple_pole_of_double_differential hm ho ((measure 2).mono fun _ h => h.2)
  obtain ⟨J,eqJ⟩ := raw_unmarked_simple_height_pole_gives_gauss_log raw normal hS E he (P 2)
    mH oH ((measure 2).mono fun _ h => h.1)
  have neg : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0<0 := by rw [ho]; exact_mod_cast (by decide : (-2:ℤ)<0)
  have large := (tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg neg)).eventually_ge_atTop 1
  obtain ⟨R,rp,good⟩ := Metric.mem_nhdsWithin_iff.mp (holP.and (eqJ.and (null.and (large.and (measure 0)))))
  have get (z : ℂ) (a : 0<‖z‖) (b : ‖z‖<R) := good (show z ∈ ball (0:ℂ) R ∩ {0}ᶜ from
    ⟨mem_ball_zero_iff.mpr b,norm_pos_iff.mp a⟩)
  have jm : MeromorphicAt (deriv J) 0 := by
    refine meromorphic_log_derivative_of_sparse_transverse_growth (H:=P 0) rp
      (fun z a b => ⟨(get z a b).1,(get z a b).2.1.1⟩) ?_ n cp ?_
    · intro z a b
      obtain ⟨_,j,nul,height,_,dx⟩ := get z a b
      rw [dx.deriv]
      exact real_gauss_log_bound_by_one_horizontal_derivative nul height j.2
    · intro ε ep
      obtain ⟨r,pos,sm,bd⟩ := sample (min ε R) (lt_min ep rp)
      refine ⟨r,pos,sm.trans_le (min_le_left _ _),?_⟩
      intro z eq
      rw [(get z (eq ▸ pos) (eq ▸ sm.trans_le (min_le_right _ _))).2.2.2.2.1]
      exact bd z eq
  have eq : immersionGaussMap Y =ᶠ[𝓝[≠] (0:ℂ)] (fun z => exp (J z)) := eqJ.mono fun _ h => h.2
  have dm : MeromorphicAt (immersionGaussLogDerivative Y) 0 := by
    apply jm.congr
    filter_upwards [eqJ,punctured_germ_eventually_local eq] with z j e
    unfold immersionGaussLogDerivative
    rw [j.2,e.deriv_eq,(j.1.differentiableAt.hasDerivAt.cexp).deriv]
    field_simp
  exact ⟨dm,raw_meromorphic_gauss_differential_order_of_height_double_pole raw normal hS E he hm ho dm⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_double_gauss_pole_of_sparse_horizontal_circles
