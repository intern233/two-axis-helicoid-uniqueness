import TwoAxisHelicoid.PaperSingleSheetShellInducedArea
import TwoAxisHelicoid.PaperPhysicalThinEnergyBallBound
import TwoAxisHelicoid.PaperFiniteOriginalRadialEnergyTail

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

/-- At every positive choice of rescaled radius a single annulus of regular single sheets suffices
to bound the total positive radial energy on the entire original
surface. No global quadratic area growth or monotonicity assumption. -/
theorem arbitrary_single_regular_annulus_forces_finite_original_radial_energy
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (t u:ℝ) (tp:0<t) (up:1<u) (reg:∀ x:E3,t≤‖x‖→‖x‖≤u*t→x∉S)
    (sing:∀ x:E3,t≤‖x‖→‖x‖≤u*t→x∈L→¬HasDoubleNormalSheets s N a l S L x):
    (s.physicalRiemannianArea.withDensity
      (fun p=>ENNReal.ofReal (regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p)))) univ < ⊤ := by
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let X:=coordinateToEuclidean ∘ s.position
  let μ:=s.physicalRiemannianArea
  let ν:=μ.withDensity (fun p=>ENNReal.ofReal (regularizedPhysicalRadialTilt (X p) (N p)))
  let K:Set E3:={x|t≤‖x‖ ∧ ‖x‖≤u*t}
  have ck:IsCompact K:= (isCompact_closedBall (0:E3) (u*t)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun x hx=>mem_closedBall_zero_iff.mpr hx.2)
  obtain ⟨b,bt,area⟩:=raw_single_sheet_compact_shell_uniform_induced_area finer A regular hits outside N nc unit orth
    ck (fun x hx=>reg x hx.1 hx.2) (fun x hx=>sing x hx.1 hx.2)
  obtain ⟨C,cn,ballBound⟩:=s.original_radial_energy_thin_ball_bound up N nc unit orth
  let R:=fun j=>t/a j
  have esc:Tendsto R (l:Filter ℕ) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro u
    let k:=max u 1
    have kp:0<k:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [(shrinks.mono_left finer).eventually_lt_const (div_pos tp kp)] with j hj
    exact (le_max_left _ _).trans ((le_div_iff₀ (A.positive j)).mpr (by nlinarith only [(lt_div_iff₀ kp).mp hj]))
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have finite:ENNReal.ofReal (C/t^2)*b<⊤:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top bt
  apply lt_of_le_of_lt _ finite
  apply (finite_radial_energy_vanishes_on_escaping_original_patches ν X cx.measurable esc finite ?_).1
  filter_upwards [area] with j h
  have aj:=A.positive j
  have sh:{p:s.carrier|R j≤‖X p‖ ∧ ‖X p‖≤u*R j}=(fun p=>a j • X p) ⁻¹' K:=by
    ext p
    change ((t/a j)≤‖X p‖ ∧ ‖X p‖≤u*(t/a j)) ↔ (t≤‖a j • X p‖ ∧ ‖a j • X p‖≤u*t)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos aj,←mul_div_assoc,div_le_iff₀ aj,le_div_iff₀ aj,mul_comm (a j)]
  have scal: C/(R j)^2=(C/t^2)*(a j)^2:=by dsimp [R];field_simp
  calc
    ν {p|‖X p‖≤R j} ≤ ENNReal.ofReal (C/(R j)^2)*μ {p|R j≤‖X p‖ ∧ ‖X p‖≤u*R j}:=ballBound (R j) (div_pos tp aj)
    _ = ENNReal.ofReal (C/t^2)*((ENNReal.ofReal (a j))^2*μ ((fun p=>a j • X p) ⁻¹' K)):=by
      rw [sh,scal,ENNReal.ofReal_mul (div_nonneg cn (sq_nonneg t)),ENNReal.ofReal_pow aj.le,mul_assoc]
    _ ≤ ENNReal.ofReal (C/t^2)*b:=mul_le_mul_of_nonneg_left h bot_le

/-- The dyadic-ratio specialization at arbitrary positive radius. -/
theorem arbitrary_single_regular_shell_forces_finite_original_radial_energy
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (t:ℝ) (tp:0<t) (reg:∀ x:E3,t≤‖x‖→‖x‖≤2*t→x∉S)
    (sing:∀ x:E3,t≤‖x‖→‖x‖≤2*t→x∈L→¬HasDoubleNormalSheets s N a l S L x):
    (s.physicalRiemannianArea.withDensity
      (fun p=>ENNReal.ofReal (regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p)))) univ < ⊤ := by
  exact arbitrary_single_regular_annulus_forces_finite_original_radial_energy finer shrinks A regular hits outside N nc unit orth t 2 tp (by norm_num) reg sing

end TwoAxisHelicoid.Paper
