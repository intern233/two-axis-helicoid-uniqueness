import TwoAxisHelicoid.PaperExhaustingDisksUniformGaussCoordinates
import TwoAxisHelicoid.PaperUniformPhysicalGaussJetExpressions
import TwoAxisHelicoid.PaperPhysicalGaussHeightMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

theorem physicalGaussHeightDensity_positive {a:ℝ} (ap:0<a) (T:E3→L[ℝ]ℝ) (q:ℂ×E3) (pos:0<T q.2) :
    0<physicalGaussHeightDensity a T q:=by
  apply sq_pos_of_pos (div_pos _ (mul_pos (mul_pos (by norm_num) ap) pos))
  linarith [normSq_nonneg q.1]

theorem inverse_physicalGaussHeightDensity_smooth {a:ℝ} (ap:0<a) (T:E3→L[ℝ]ℝ) :
    ContDiffOn ℝ ∞ (fun q=>(physicalGaussHeightDensity a T q)⁻¹) {q:ℂ×E3|0<T q.2}:=
  (physicalGaussHeightDensity_smooth ap T).inv (fun q hq=>(physicalGaussHeightDensity_positive ap T q hq).ne')

/-- On every bounded intrinsic height ball all centers admit genuine
local coordinates for their disk with simultaneous uniform physical,
Gauss, height metric and reciprocal metric estimates. -/
theorem exhausting_disks_have_bounded_geometry_height_charts
    {ι:Type} [Nonempty ι] (l:Filter ι) {T:E3→L[ℝ]ℝ} (unit:‖T‖≤1) (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p:ι→cm1OpenDisk 1) {C:Set E3} (compact:IsCompact C) (non:C.Nonempty)
    (inside:C⊆{v:E3|0<T v}) (anchors:∀ j,(Y j).X (p j)∈C) {R:ℝ} (rp:0≤R) :
    ∃ a c B δ:ℝ,0<a ∧ 0<c ∧ 0<δ ∧ δ<1/8192 ∧
      (∀ {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f:ℂ×E3→V),
        ContDiffOn ℝ ∞ f {q:ℂ×E3|0<T q.2} →
        ∀ n:ℕ,∃ M:ℝ,∀ P:PhysicalGaussPatch a,c≤T (P.W 0) → ‖P.W 0‖≤B →
          ∀ w∈closedBall (0:ℂ) (δ/2),‖iteratedFDeriv ℝ n (fun v=>f (P.G v,P.W v)) w‖≤M) ∧
      ∀ᶠ j in l,∀ q:cm1OpenDisk 1,riemannianEDistOf (Y j).heightMetric (p j) q≤ENNReal.ofReal R →
       ∃ (F:ℂ→cm1OpenDisk 1) (P:PhysicalGaussPatch a),F 0=q ∧ P.W=(fun z=>(Y j).X (F z)) ∧
         c≤T (P.W 0) ∧ ‖P.W 0‖≤B ∧
         ∀ w∈ball (0:ℂ) (1/4096),IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F w ∧
           ∀ v u:ℂ,pullbackMetricCoefficients (Y j).heightMetric F w v u=
              physicalGaussHeightDensity a T (P.G w,P.W w)*inner ℝ v u := by
  classical
  obtain ⟨K,kc,ins,clip⟩:=exists_compact_trapping_height_metric_balls T unit compact non inside R
  have trapped (j:ι) (q:cm1OpenDisk 1) (hq:riemannianEDistOf (Y j).heightMetric (p j) q≤ENNReal.ofReal R):(Y j).X q∈K:=
    clip (Y j).heightMetric (fun z:cm1OpenDisk 1=>(Y j).X z)
      ((euclidean_chart_restriction_smooth _ _ (Y j).smooth).of_le (by simp)) (fun z=>(Y j).positive z z.2)
      (Y j).speed (p j) (anchors j) q hq rp
  let j0:ι:=Classical.choice inferInstance
  have nonK:K.Nonempty:=⟨_,trapped j0 (p j0) (by simp [riemannianEDistOf,Manifold.riemannianEDist_self])⟩
  obtain ⟨b,hb,minimal⟩:=kc.exists_isMinOn nonK T.continuous.continuousOn
  obtain ⟨B,upper⟩:=kc.bddAbove_image (f:=fun x:E3=>‖x‖) continuous_norm.continuousOn
  obtain ⟨a,ap,late⟩:=exhausting_closed_disks_have_uniform_gauss_coordinates l Y escaping kc ins
  obtain ⟨δ,dp,small,jets⟩:=controlled_gauss_patches_bound_all_smooth_expressions ap (ins hb) T unit B
  refine ⟨a,T b,B,δ,ap,ins hb,dp,small,@jets,?_⟩
  filter_upwards [late] with j coord q hq
  obtain ⟨F,P,zero,loc,agree⟩:=(coord q (trapped j q hq)).actual_patch ap
  have center:P.W 0=(Y j).X q:=by simpa only [zero] using congrFun agree 0
  refine ⟨F,P,zero,agree,center ▸ minimal (trapped j q hq),center ▸ upper ⟨_,trapped j q hq,rfl⟩,?_⟩
  intro w hw
  exact ⟨loc w hw,actual_height_metric_in_physical_gauss_chart _ ap P agree (loc w hw) hw⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exhausting_disks_have_bounded_geometry_height_charts
