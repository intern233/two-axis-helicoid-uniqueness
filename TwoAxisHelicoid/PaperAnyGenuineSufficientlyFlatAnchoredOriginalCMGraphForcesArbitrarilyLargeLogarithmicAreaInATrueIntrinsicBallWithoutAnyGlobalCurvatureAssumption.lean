import TwoAxisHelicoid.PaperARealEmbeddedAnchoredMultigraphCanBeRotatedAndOrientedToAnOrderedLogarithmicRectangleWithoutChangingAnyMaterialPointOrProjectedRadius
import TwoAxisHelicoid.PaperEveryGenuineSmallSlopeAnchoredOriginalMultigraphControlsAllMaterialInRelativeCurvatureWindowsAlongItsEntireIntermediateGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure

/-- A sufficiently flat actual embedded anchored graph on the original surface has
arbitrarily large quadratic-times-logarithmic area in one linearly sized intrinsic
ball. The anchor lies within twice the chosen inner radius of the original center.
The only clearance hypothesis concerns the location of the center relative to the
outer observation radius and a fixed compact core. -/
theorem every_sufficiently_flat_true_original_anchored_cm_graph_forces_arbitrarily_large_intrinsic_area_without_any_global_curvature_decay
    (s : PaperSurface) {K : ℝ} (kp : 0<K) :
    ∃ σ₀>0, ∃ Q>0, ∀ n:ℕ, ∃ J>0, ∃ B>0, ∀ᶠ t:ℝ in atTop,∀x₀:ℝ,
      let r:=Real.exp x₀
      let R:=Real.exp (x₀+t)
      let X:=coordinateToEuclidean ∘ s.position
      ∀ {q:s.carrier}{ℓ L σ b:ℝ} (G:OriginalAnchoredBlowupGraph X s.position q ℓ L n σ b),
      2*utsGrowthSheets+24≤(n:ℝ) → 0<ℓ → 0≤σ → σ≤σ₀ →
      J*ℓ≤r → 2048*R≤L → B+Q*R≤‖X q‖ →
      let anchor:=G.Ψ ((⟨x₀,-Real.pi⟩:ℂ)+((G.α+2*Real.pi*(n:ℝ):ℝ):ℂ)*I)
      dist (X anchor) (X q)≤2*r ∧
        ENNReal.ofReal (K*R^2*t) ≤ s.physicalRiemannianArea
          {v|riemannianEDistOf s.physicalInducedMetric anchor v<ENNReal.ofReal ((4*Real.exp 1+2)*R)} := by
  obtain ⟨C,c1,σc,cp,Q,qp,all⟩:=a_single_sufficiently_flat_anchored_multigraph_controls_all_original_curvature_on_proportional_spatial_windows_along_its_whole_intermediate_annulus
  obtain ⟨ε,ep,long⟩:=curvature_control_only_near_a_single_initial_graph_forces_arbitrarily_large_true_intrinsic_ball_area s c1 kp
  refine ⟨min σc (min ε (1/2)),lt_min cp (lt_min ep (by norm_num)),Q,qp,?_⟩
  intro n
  obtain ⟨J,jp,surfaces⟩:=all n
  obtain ⟨B,bp,reg⟩:=surfaces s
  let E:=4+2*Real.pi*(n:ℝ)
  have e4 : 4≤E := by dsimp only [E];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n : (0:ℝ)≤n)]
  let J' := J+1000*E
  have j'p : 0<J' := by dsimp only [J'];linarith only [jp,e4]
  refine ⟨J',j'p,B,bp,?_⟩
  filter_upwards [long,eventually_gt_atTop (0:ℝ)] with t area tp
  intro x₀ r R X q ℓ L σ b G count lp sn small inner outer room
  have turns : 2≤n := by
    have hn : (2:ℝ)≤n := by linarith only [count,utsGrowthSheets_gt_ten]
    exact_mod_cast hn
  have rp : 0<r:=Real.exp_pos _
  have Rp : 0<R:=Real.exp_pos _
  have rR : r≤R := Real.exp_le_exp.mpr (by linarith only [tp])
  have tc : σ≤σc := small.trans (min_le_left _ _)
  have se : σ≤ε := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have sh : σ≤1/2 := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have jl : J*ℓ≤r := (mul_le_mul_of_nonneg_right (show J≤J' by dsimp only [J'];linarith only [e4]) lp.le).trans inner
  have el : 1000*(E*ℓ)≤r := by
    change (J+1000*E)*ℓ≤r at inner
    nlinarith only [inner,mul_pos jp lp]
  have c4 := mul_le_mul_of_nonneg_right e4 lp.le
  have smallL : ℓ<L := by linarith only [c4,el,rR,outer,Rp]
  have emb : Injective (fun v:s.carrier=>s.position v-s.position q) := fun _ _ h=>s.closedEmbedding.injective (sub_left_inj.mp h)
  obtain ⟨T,v,mg,absH,ord,maps⟩:=a_genuine_embedded_multigraph_has_an_ordered_standard_angular_presentation_with_the_same_material_and_absolute_heights emb G.graph G.embedded sn sh
  let φ:=G.α+2*Real.pi*(n:ℝ)
  let F:=fun z:ℂ=>z+(φ:ℂ)*I
  let ψ:=G.Ψ ∘ F
  let Ω:=almostFlatLogRegion (r/400) (2048*R) (-(2*Real.pi*(n:ℝ))) n
  let U:=almostFlatLogRegion (ℓ/4) L (-(2*Real.pi*(n:ℝ))) n
  have inc : Ω⊆U:=almost_flat_log_region_mono (by positivity)
    (by linarith only [c4,el,lp]) (by positivity) outer le_rfl le_rfl
  have re (z:ℂ):(F z).re=z.re := by simp [F]
  have gm := mg.mono inc sn se
  have mv : SublinearSepMinimalGraph v Ω := by
    refine ⟨fun z hz=>mg.smooth z (inc hz),fun z hz=>mg.minimal z (inc hz),?_⟩
    intro z hz
    exact (mg.gradient z (inc hz)).trans (by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sn sh 2) (Real.exp_pos (2*z.re)).le])
  have ring (z:ℂ)(hz:z∈Ω) : ℓ≤Real.exp z.re := by
    have radial: r/400 < Real.exp z.re := (mem_almostFlatLogRegion_exp_re (by positivity) (by positivity) hz).1
    linarith only [radial,el,c4,lp]
  have height (z:ℂ)(hz:z∈Ω):|v z|≤3*(r/100)+ε*Real.exp z.re := by
    have radial:Real.log ℓ≤(F z).re := (Real.log_le_log lp (ring z hz)).trans_eq ((Real.log_exp _).trans (re z).symm)
    have h:=G.height_le_of_inner_anchor (fun _=>rfl) lp smallL sn (maps z (inc hz)) radial
    change |G.u (F z)|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+Real.exp (F z).re) at h
    rw [re z] at h
    rw [absH]
    have en : 2*Real.pi*(n:ℝ)*ℓ=E*ℓ-4*ℓ := by dsimp only [E];ring
    rw [en] at h
    have nn : 0≤E*ℓ-4*ℓ := by linarith only [c4]
    nlinarith only [h,el,c4,mul_le_mul_of_nonneg_right sh nn,mul_le_mul_of_nonneg_right se (Real.exp_pos z.re).le,lp]
  have tube (z:ℂ)(hz:z∈Ω)(lo:x₀≤z.re)(hi:z.re≤x₀+t)(p:s.carrier)
      (near:dist (X p) (X (ψ z))≤Real.exp z.re/(1000*C)) :
      surfaceCurvatureScale s.position p≤4*C/Real.exp z.re := by
    have zr : r≤Real.exp z.re:=Real.exp_le_exp.mpr lo
    have zR : Real.exp z.re≤R:=Real.exp_le_exp.mpr hi
    have ctl := reg 1 zero_lt_one q (ℓ:=ℓ) (L:=L) (σ:=σ) (b:=b)
    have xeq : (fun p:s.carrier=>(1:ℝ) • coordinateToEuclidean (s.position p))=X := funext fun p=>one_smul _ _
    have yeq : (fun p:s.carrier=>(1:ℝ) • s.position p)=s.position := funext fun p=>one_smul _ _
    dsimp only at ctl
    rw [xeq,yeq] at ctl
    simp only [one_mul] at ctl
    have here:=ctl G turns lp sn tc (F z) (maps z (inc hz))
    rw [re z] at here
    simp only [one_smul] at here
    change B+Q*R≤‖coordinateToEuclidean (s.position q)‖ at room
    exact here (jl.trans zr) (by linarith only [zR,outer,Rp])
      (by linarith only [room,mul_le_mul_of_nonneg_left zR qp.le]) p near
  obtain ⟨close,mass⟩:=area x₀ (y:=q) count gm.orthogonal gm.graph mv
    (fun z hz=>almostFlatMultigraph_utsMgSlope_le gm ep.le hz) height
    (fun z hz hs=>ord z (inc hz) (inc hs)) tube
  exact ⟨close,mass⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_flat_true_original_anchored_cm_graph_forces_arbitrarily_large_intrinsic_area_without_any_global_curvature_decay
