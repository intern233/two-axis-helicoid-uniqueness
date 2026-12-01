import TwoAxisHelicoid.PaperOriginalGraphEndClauses
import TwoAxisHelicoid.PaperHelicoidTubeTheorem
import TwoAxisHelicoid.PaperStandardPosition

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric Bornology
open scoped Topology ContDiff Manifold

/-- The actual original graph function is zero at the far vertical
axis, and the graph parameter there is exactly (0,s/p). -/
theorem original_paper_graph_zero_on_far_axis {M K:Set E3} {W:Set (ℝ × ℝ)}
    {u:ℝ × ℝ → ℝ} {p:ℝ} (tails:HasConnectedCompactTails M) (hp:p≠0)
    (h:OriginalGraphWitness M p K W u) (axis:x3Axis⊆M) :
    ∀ᶠ s:ℝ in cobounded ℝ,(0,s/p)∈W ∧ u (0,s/p)=0 := by
  obtain ⟨hK,hKM,_,hWc,_,⟨e,he⟩,decay⟩:=h
  obtain ⟨R,small⟩:=graph_decay_radius decay |p| (abs_pos.mpr hp)
  obtain ⟨C,compact,_,contains,cover⟩:=
    original_graph_bounded_parameter_image_compact tails hp hK hKM hWc e he decay R
  obtain ⟨B,bound⟩:=compact.isBounded.exists_norm_le
  obtain ⟨T,source,_,formula,_,_,_⟩:=paper_signed_pitch_normal_tube hp
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop B] with s far
  have normAxis:‖coordinateToEuclidean ![0,0,s]‖=‖s‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  have outside:coordinateToEuclidean ![0,0,s]∉C := by
    intro hin
    have hbound:=bound _ hin
    rw [normAxis] at hbound
    exact far.not_ge hbound
  have away:coordinateToEuclidean ![0,0,s]∉K := fun hk => outside (contains hk)
  let q:(M\K:Set E3):=⟨coordinateToEuclidean ![0,0,s],axis ⟨s,rfl⟩,away⟩
  let b:W:=e.symm q
  have eq:helicoidMap p b+u b • helicoidNormal p b=coordinateToEuclidean ![0,0,s] :=
    (he b).symm.trans (congrArg Subtype.val (e.apply_symm_apply q))
  have farb:R<‖(b:ℝ × ℝ)‖ := by
    by_contra hn
    exact outside (eq ▸ cover b b.property (le_of_not_gt hn))
  have hsmall:=small b b.property farb
  have same:T ((b:ℝ × ℝ),u b)=T ((0,s/p),0) := by
    rw [formula,formula,zero_smul,add_zero,eq]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp
    field_simp
  have bsrc:((b:ℝ × ℝ),u b)∈T.source := by rw [source];exact hsmall
  have zsrc:(((0,s/p),0):((ℝ × ℝ) × ℝ))∈T.source := by
    rw [source]
    change |(0:ℝ)|< |p|
    simpa only [abs_zero] using abs_pos.mpr hp
  have vals:=T.injOn bsrc zsrc same
  have first:(b:ℝ × ℝ)=(0,s/p):=congrArg Prod.fst vals
  have second:u b=0:=congrArg Prod.snd vals
  exact ⟨first ▸ b.property,first ▸ second⟩

theorem paper_axis_parameter_escapes {p:ℝ} (hp:p≠0) :
    Tendsto (fun s:ℝ => ((0,s/p):ℝ × ℝ)) (cobounded ℝ) (cobounded (ℝ × ℝ)) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  have h:Tendsto (fun s:ℝ => ‖s‖/|p|) (cobounded ℝ) atTop:=
    tendsto_norm_cobounded_atTop.atTop_div_const (abs_pos.mpr hp)
  convert h using 1
  funext s
  simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_div]
  exact max_eq_right (div_nonneg (abs_nonneg s) (abs_nonneg p))

/-- The original radial graph derivative tends to zero along both
far-axis directions, directly from the stated C1 decay. -/
theorem original_paper_graph_axis_radial_derivative {M K:Set E3} {W:Set (ℝ × ℝ)}
    {u:ℝ × ℝ → ℝ} {p:ℝ} (hp:p≠0) (h:OriginalGraphWitness M p K W u)
    (inside:∀ᶠ s:ℝ in cobounded ℝ,(0,s/p)∈W) :
    Tendsto (fun s:ℝ => fderiv ℝ u (0,s/p) (1,0)) (cobounded ℝ) (𝓝 0) := by
  have parameters:Tendsto (fun s:ℝ => ((0,s/p):ℝ × ℝ))
      (cobounded ℝ) (cobounded (ℝ × ℝ)⊓𝓟 W):=
    tendsto_inf.mpr ⟨paper_axis_parameter_escapes hp,tendsto_principal.mpr inside⟩
  have dec:=h.2.2.2.2.2.2.comp parameters
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
  · apply Eventually.of_forall
    intro s
    have pos:0<(0:ℝ)^2+p^2:=by positivity
    have low:|fderiv ℝ u (0,s/p) (1,0)|≤helicoidGradNorm p u (0,s/p) := by
      rw [helicoidGradNorm]
      apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
      nlinarith [div_nonneg (sq_nonneg (fderiv ℝ u (0,s/p) (0,1))) pos.le,sq_abs (fderiv ℝ u (0,s/p) (1,0))]
    simpa only [Real.norm_eq_abs] using low.trans (le_add_of_nonneg_left (abs_nonneg (u (0,s/p))))
  · exact dec

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_paper_graph_zero_on_far_axis
#print axioms TwoAxisHelicoid.Paper.paper_axis_parameter_escapes
#print axioms TwoAxisHelicoid.Paper.original_paper_graph_axis_radial_derivative
