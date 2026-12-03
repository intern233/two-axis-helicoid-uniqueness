import TwoAxisHelicoid.PaperIntrinsicAffineCurveVelocity
import TwoAxisHelicoid.PaperTransverseCurveCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.DiscreteSubset

/-! Local regularity controls the diagonal of the double-point locus. At every transverse
intersection its two real parameter neighborhoods meet in exactly the specified point. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Every regular germ of a real curve on a Riemann surface is injective on an open
interval about its base parameter. -/
theorem SmoothRegularSurfaceGerm.exists_ball_injective {f : ℝ → Y} {x : ℝ} (h : SmoothRegularSurfaceGerm f x) :
    ∃ ε>0,InjOn f (ball x ε) := by
  let c := chartAt ℂ (f x)
  let F := c ∘ f
  have hf : ContDiffAt ℝ ∞ F x := (contMDiffAt_iff_target.mp h.smooth).2.contDiffAt
  let a := deriv F x
  have na : a≠0 := h.regular
  have proj : ∃ ℓ : ℂ →L[ℝ] ℝ,ℓ a≠0 := by
    by_cases z : a.re=0
    · refine ⟨Complex.imCLM,fun k=>na (Complex.ext ?_ ?_)⟩
      · simpa using z
      · simpa using k
    · exact ⟨Complex.reCLM,z⟩
  obtain ⟨ℓ,nz⟩ := proj
  have deriv' : HasDerivAt (ℓ ∘ F) (ℓ a) x := ℓ.hasFDerivAt.comp_hasDerivAt x (hf.differentiableAt (by simp)).hasDerivAt
  have st : HasStrictDerivAt (ℓ ∘ F) (ℓ a) x := (ℓ.contDiff.contDiffAt.comp x hf).hasStrictDerivAt' deriv' (by simp)
  obtain ⟨ε,ep,V⟩ := Metric.mem_nhds_iff.mp (st.eventually_left_inverse nz)
  refine ⟨ε,ep,?_⟩
  intro t ht s hs eq
  exact (V ht).symm.trans ((congrArg (st.localInverse (ℓ ∘ F) (ℓ a) x nz) (congrArg (fun y=>ℓ (c y)) eq)).trans (V hs))

theorem regular_closed_curve_locally_injective (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (x : OrientationCircle) :
    ∃ U : Set OrientationCircle,IsOpen U ∧ x∈U ∧ InjOn u.map U := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  have g : SmoothRegularSurfaceGerm (circleRealParameter u.map) t := ⟨hu t,u.regular t⟩
  obtain ⟨ε,ep,inj⟩ := g.exists_ball_injective
  let q := fun t : ℝ=>(t : OrientationCircle)
  refine ⟨q '' ball t ε,(QuotientAddGroup.isOpenMap_coe : IsOpenMap q) _ isOpen_ball,⟨t,mem_ball_self ep,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
  exact congrArg q (inj ha hb h)

private theorem doublePoint_chart_smooth_at [IsManifold 𝓘(ℂ) ω Y] (y : Y) {w : Y} (hw : w∈(chartAt ℂ y).source) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (chartAt ℂ y) w := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) y) hw)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le (by simp)⟩

/-- In real parameters, a transverse coincidence of two smooth curves on the surface
is isolated among ordered pairs of points. -/
theorem surface_transverse_coincidence_isolated [IsManifold 𝓘(ℂ) ω Y] {f g : ℝ → Y}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ f) (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ g)
    (a b : ℝ) (hc : f a=g b) :
    let c := chartAt ℂ (f a)
    crossingDeterminant (deriv (c ∘ f) a) (deriv (c ∘ g) b) ≠ 0 →
    ∃ ε>0,∀ t∈ball a ε,∀ s∈ball b ε,f t=g s → t=a ∧ s=b := by
  intro c tr
  let l := fun t : ℝ=>f (t+a)
  let r := fun t : ℝ=>g (t+b)
  have sl : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ l := hf.comp ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun t : ℝ=>t+a)).contMDiff)
  have sr : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ r := hg.comp ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun t : ℝ=>t+b)).contMDiff)
  let U := l ⁻¹' c.source
  let V := r ⁻¹' c.source
  have ou : IsOpen U := c.open_source.preimage sl.continuous
  have ov : IsOpen V := c.open_source.preimage sr.continuous
  have zl : l 0=f a := by simp [l]
  have zr : r 0=f a := by simp [r,hc]
  have zu : (0:ℝ)∈U := by change l 0∈c.source; rw [zl]; exact mem_chart_source ℂ (f a)
  have zv : (0:ℝ)∈V := by change r 0∈c.source; rw [zr]; exact mem_chart_source ℂ (f a)
  have su : ContDiffOn ℝ ∞ (c ∘ l) U := fun t ht=>
    ((doublePoint_chart_smooth_at (f a) ht).comp t (sl t)).contDiffAt.contDiffWithinAt
  have sv : ContDiffOn ℝ ∞ (c ∘ r) V := fun t ht=>
    ((doublePoint_chart_smooth_at (f a) ht).comp t (sr t)).contDiffAt.contDiffWithinAt
  have tr' : crossingDeterminant (deriv (c ∘ l) 0) (deriv (c ∘ r) 0)≠0 := by
    change crossingDeterminant (deriv (fun t=>(c ∘ f) (t+a)) 0) (deriv (fun t=>(c ∘ g) (t+b)) 0)≠0
    simpa only [deriv_comp_add_const,zero_add] using tr
  obtain ⟨ε,e,ep,m,_,real,imag,_,_⟩ := transverse_curve_germs_simultaneous_chart ou ov zu zv su sv univ
    univ_mem (congrArg c (zl.trans zr.symm)) tr'
  refine ⟨ε,ep,?_⟩
  intro t ht s hs eq
  have rt : ((t-a:ℝ):ℂ)∈ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mem_ball,Real.dist_eq] using ht
  have is_ : ((s-b:ℝ):ℂ)*I∈ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mem_ball,Real.dist_eq] using hs
  have h : ((t-a:ℝ):ℂ)=((s-b:ℝ):ℂ)*I := e.injOn (m rt) (m is_) (by
    rw [real,imag]
    change c (f (t-a+a))=c (g (s-b+b))
    simpa only [sub_add_cancel] using congrArg c eq)
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  simp at hR hI
  exact ⟨by linarith,by linarith⟩

def surfaceCurveDoublePairs (u : C(OrientationCircle,Y)) : Set (OrientationCircle×OrientationCircle) :=
  {p | p.1≠p.2 ∧ u p.1=u p.2}

def surfaceCurveSelfTransverse (u : C(OrientationCircle,Y)) : Prop :=
  ∀ a b : ℝ,(a:OrientationCircle)≠(b:OrientationCircle) → u (a:OrientationCircle)=u (b:OrientationCircle) →
    let c := chartAt ℂ (u (a:OrientationCircle))
    crossingDeterminant (deriv (c ∘ circleRealParameter u) a) (deriv (c ∘ circleRealParameter u) b)≠0

theorem regular_closed_curve_doublePairs_closed [T2Space Y] (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) :
    IsClosed (surfaceCurveDoublePairs u.map) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases same : p.1=p.2
  · obtain ⟨U,ou,mu,inj⟩ := regular_closed_curve_locally_injective u hu p.1
    have v : p∈U ×ˢ U := ⟨mu,same ▸ mu⟩
    exact mem_of_superset ((ou.prod ou).mem_nhds v) (fun q hq dq=>dq.1 (inj hq.1 hq.2 dq.2))
  · have ne : u.map p.1≠u.map p.2 := fun e=>hp ⟨same,e⟩
    have V : IsOpen {q : OrientationCircle×OrientationCircle | u.map q.1≠u.map q.2} :=
      (isClosed_eq (u.map.continuous.comp continuous_fst) (u.map.continuous.comp continuous_snd)).isOpen_compl
    exact mem_of_superset (V.mem_nhds ne) (fun q hq dq=>hq dq.2)

/-- In the original geometric sense of transverse tangent lines, a compact smooth
regular immersed circle has only finitely many ordered off-diagonal double points. -/
theorem selfTransverse_regular_circle_has_finite_double_pairs [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (transverse : surfaceCurveSelfTransverse u.map) : (surfaceCurveDoublePairs u.map).Finite := by
  apply (regular_closed_curve_doublePairs_closed u hu).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro ⟨x,y⟩ hxy
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨ε,ep,only⟩ := surface_transverse_coincidence_isolated hu hu a b hxy.2 (transverse a b hxy.1 hxy.2)
  let q := fun t : ℝ=>(t : OrientationCircle)
  let A := q '' ball a ε
  let B := q '' ball b ε
  have op (t : ℝ) : IsOpen (q '' ball t ε) := (QuotientAddGroup.isOpenMap_coe : IsOpenMap q) _ isOpen_ball
  refine ⟨A ×ˢ B,(op a).prod (op b),?_⟩
  ext v
  constructor
  · rintro ⟨⟨⟨t,ht,et⟩,⟨s,hs,es⟩⟩,hd⟩
    have eq : u.map (q t)=u.map (q s) := (congrArg u.map et).trans (hd.2.trans (congrArg u.map es.symm))
    obtain ⟨ea,eb⟩ := only t ht s hs eq
    exact Prod.ext (et.symm.trans (congrArg q ea)) (es.symm.trans (congrArg q eb))
  · rintro rfl
    exact ⟨⟨⟨a,mem_ball_self ep,rfl⟩,⟨b,mem_ball_self ep,rfl⟩⟩,hxy⟩

end TwoAxisHelicoid.Paper
