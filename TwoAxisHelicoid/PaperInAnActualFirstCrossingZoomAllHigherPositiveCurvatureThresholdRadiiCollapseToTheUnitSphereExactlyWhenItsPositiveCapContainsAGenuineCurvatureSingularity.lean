import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Higher thresholds are tested on the original positive halfspace.
Their radii pinch onto the unit sphere precisely when its prescribed
closed positive cap contains a genuine concentration point. -/
theorem convergence_of_all_higher_positive_first_crossing_radii_to_one_is_equivalent_to_a_genuine_secondary_curvature_concentration_on_the_positive_unit_sphere_cap
    (s:PaperSurface)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(o:ℕ→E3)(n:E3){γ:ℝ}(gp:0<γ)
    (z:ℕ→ℕ→s.carrier){H:ℕ→ℝ}(hp:∀j,0<H j)(grow:Tendsto H atTop atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let Z:=fun i (u:s.carrier)=>(t i)⁻¹ • (X i u-o i)
    let κ:=fun i (u:s.carrier)=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) u
    let R:=fun j i=>‖Z i (z j i)‖
    (∀j:ℕ,∀ᶠ i in (l:Filter ℕ),1≤R j i ∧ H j≤R j i*κ i (z j i) ∧
      γ*R j i≤ inner ℝ (Z i (z j i)) n ∧ ∀u:s.carrier,0≤ inner ℝ (Z i u) n→‖Z i u‖<R j i→‖Z i u‖*κ i u<H j)→
    ((∀j:ℕ,Tendsto (R j) (l:Filter ℕ) (𝓝 1)) ↔
      ∃x∈ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ),‖x‖=1 ∧ γ≤ inner ℝ x n) := by
  classical
  intro X Z κ R test
  let A:=sphere (0:E3) 1 ∩ {x:E3|γ≤ inner ℝ x n}
  have compact:IsCompact A:=(isCompact_sphere 0 1).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  constructor
  · intro limits
    by_contra fail
    have regular:∀x∈A,x∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ):=fun x hx hit=>fail ⟨x,hit,by simpa only [mem_sphere,dist_zero_right] using hx.1,hx.2⟩
    obtain ⟨U,op,inc,C,cp,cap⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l compact regular
    obtain ⟨j,big⟩:=(grow.eventually_gt_atTop (2*C)).exists
    let v:=fun i=>(R j i)⁻¹ • Z i (z j i)
    have unit:∀ᶠ i in (l:Filter ℕ),v i∈A:=by
      filter_upwards [test j] with i f
      have rp:0<R j i:=zero_lt_one.trans_le f.1
      refine ⟨mem_sphere.mpr ?_,?_⟩
      · rw [dist_zero_right,show v i=(R j i)⁻¹ • Z i (z j i) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le]
        exact inv_mul_cancel₀ rp.ne'
      · change γ≤ inner ℝ ((R j i)⁻¹ • _) n
        rw [real_inner_smul_left,←div_eq_inv_mul,le_div_iff₀ rp];exact f.2.2.1
    obtain ⟨x,member,atx⟩:=compact.ultrafilter_le_nhds' (l.map v) unit
    have lim:Tendsto v (l:Filter ℕ) (𝓝 x):=atx
    have near:Tendsto (fun i=>Z i (z j i)) (l:Filter ℕ) (𝓝 x):=by
      have scaled:Tendsto (fun i=>R j i • v i) (l:Filter ℕ) (𝓝 x):=by simpa only [one_smul] using (limits j).smul lim
      apply scaled.congr'
      filter_upwards [test j] with i f
      dsimp only [v]
      rw [smul_smul,mul_inv_cancel₀ (zero_lt_one.trans_le f.1).ne',one_smul]
    have contra:∀ᶠ i in (l:Filter ℕ),False:=by
      filter_upwards [test j,(limits j).eventually_lt_const (show (1:ℝ)<2 by norm_num),near.eventually (op.mem_nhds (inc member)),cap] with i f small u bound
      have upper:κ i (z j i)≤C:=bound _ u
      have against:=f.2.1.trans (mul_le_mul_of_nonneg_left upper (zero_le_one.trans f.1))
      nlinarith only [against,big,mul_lt_mul_of_pos_right small cp]
    exact contra.exists.elim (fun _ h=>h)
  · rintro ⟨x,hit,unit,atx⟩ j
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let U:={y:E3|0< inner ℝ y n ∧ 1/2<‖y‖ ∧ ‖y‖<1+ε}
    have op₁:IsOpen {y:E3|0< inner ℝ y n}:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have op₂:IsOpen {y:E3|1/2<‖y‖}:=isOpen_lt continuous_const continuous_norm
    have op₃:IsOpen {y:E3|‖y‖<1+ε}:=isOpen_lt continuous_norm continuous_const
    have openU:IsOpen U:=op₁.inter (op₂.inter op₃)
    have mem:x∈U:=⟨gp.trans_le atx,by rw [unit];norm_num,by rw [unit];linarith⟩
    obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp openU x mem
    filter_upwards [hit r rp (2*H j),test j] with i ⟨u,close,large⟩ f
    have inside:Z i u∈U:=sub close
    change 2*H j<κ i u at large
    have pos:0<κ i u:=by linarith only [hp j,large]
    have sooner:R j i≤‖Z i u‖:=by
      apply le_of_not_gt
      intro early
      have no:=f.2.2.2 u inside.1.le early
      nlinarith only [no,mul_lt_mul_of_pos_right inside.2.1 pos,large]
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr f.1)]
    linarith only [sooner,inside.2.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.convergence_of_all_higher_positive_first_crossing_radii_to_one_is_equivalent_to_a_genuine_secondary_curvature_concentration_on_the_positive_unit_sphere_cap
