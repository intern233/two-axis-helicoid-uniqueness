import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.PaperSingleSheetShellHausdorffMass
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section

/-- Compactness produces a single uniform bound for a family of
outer measures, all measured at the same scale index. -/
theorem compact_uniform_mass_for_changing_measures {E ι:Type*} [TopologicalSpace E]
    (m:ι→Set E→ℝ≥0∞) (empty:∀ j,m j ∅=0) (mono:∀ j,Monotone (m j))
    (unions:∀ j U V,m j (U∪V) ≤ m j U + m j V) {l:Filter ι} {K:Set E} (compact:IsCompact K)
    (localMass:∀ x∈K,∃ U∈𝓝 x,∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,m j U≤b):
    ∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,m j K≤b:=by
  apply compact.induction_on (p:=fun H=>∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,m j H≤b)
  · exact ⟨0,by simp,.of_forall (fun j=>le_of_eq (empty j))⟩
  · rintro U V inc ⟨b,bt,ev⟩
    exact ⟨b,bt,ev.mono (fun j h=>(mono j inc).trans h)⟩
  · rintro U V ⟨b,bt,eb⟩ ⟨c,ct,ec⟩
    refine ⟨b+c,ENNReal.add_lt_top.mpr ⟨bt,ct⟩,?_⟩
    filter_upwards [eb,ec] with j jb jc
    exact (unions j U V).trans (add_le_add jb jc)
  · intro x hx
    obtain ⟨U,near,tail⟩:=localMass x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds near,tail⟩

/-- Actual intrinsic area (in the original surface's induced Riemannian
metric) of the whole physical compact shell is uniformly quadratic at
all indices of a single tail of the blowdown ultrafilter. -/
theorem raw_single_sheet_compact_shell_uniform_induced_area
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {K:Set E3} (compact:IsCompact K) (reg:∀ x∈K,x∉S)
    (single:∀ x∈K, x∈L→¬HasDoubleNormalSheets s N a l S L x):
    ∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in (l:Filter ℕ),(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea
      ((fun q=>a j • coordinateToEuclidean (s.position q)) ⁻¹' K)≤b:=by
  let X:=fun j (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  let m:=fun j (U:Set E3)=>(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (X j ⁻¹' U)
  change ∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in (l:Filter ℕ),m j K≤b
  refine compact_uniform_mass_for_changing_measures m (fun j=>by simp [m]) (fun j _ _ h=>mul_le_mul_of_nonneg_left (measure_mono (preimage_mono h)) bot_le) ?_ compact ?_
  · intro j U V
    change (ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (X j ⁻¹' (U∪V)) ≤
      (ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (X j ⁻¹' U)+(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (X j ⁻¹' V)
    rw [preimage_union,←mul_add]
    exact mul_le_mul_of_nonneg_left (measure_union_le _ _) bot_le
  · intro x hx
    by_cases inside:x∈L
    · obtain ⟨r,B,D,rp,_,room,graph⟩:=raw_no_double_sheets_eventually_one_actual_tangent_graph finer A ⟨inside,reg x hx⟩
        (regular x (reg x hx)) (hits x inside) N continuous unit orth (single x hx inside)
      let U:=ball (0:ℂ) (5*r)
      let k:=ENNReal.ofReal (4/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))
      have f:(modelHaar (E:=ℂ)) U<⊤:=(measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:ℂ) (5*r)).measure_lt_top
      refine ⟨ball x r,ball_mem_nhds x rp,k*(modelHaar (E:=ℂ)) U,ENNReal.mul_lt_top ENNReal.ofReal_lt_top f,?_⟩
      filter_upwards [graph] with j g
      obtain ⟨p,_,G,cover⟩:=g
      have inc:X j ⁻¹' ball x r⊆G.complexParameter (unit p) '' U:=fun q h=>cover q (mem_ball.mp h)
      exact (mul_le_mul_of_nonneg_left (measure_mono inc) bot_le).trans
        (rescaled_single_tangent_graph_riemannian_area_bound (A.positive j) G (unit p) isOpen_ball.measurableSet (ball_subset_ball room.le))
    · obtain ⟨U,near,miss⟩:=outside x inside
      refine ⟨U,near,0,by simp,?_⟩
      filter_upwards [finer miss] with j none
      have eq:X j ⁻¹' U=∅:=eq_empty_iff_forall_notMem.mpr (fun q=>none q)
      simp only [m,eq,measure_empty,mul_zero,le_rfl]
end
end TwoAxisHelicoid.Paper
