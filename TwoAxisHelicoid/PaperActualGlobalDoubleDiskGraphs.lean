import TwoAxisHelicoid.PaperActualCoverNormalWindows
import TwoAxisHelicoid.PaperCoverChartNormalAtCenter
import TwoAxisHelicoid.PaperRawParameterTransversality
import TwoAxisHelicoid.PaperControlledPhysicalDiskGraphs
import TwoAxisHelicoid.PaperActualFixedCenterPair
import TwoAxisHelicoid.PaperSmoothPhysicalChartNormal
import TwoAxisHelicoid.PaperScaledPhysicalChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A single genuine double normal seed on a regular leaf of a blowdown yields two strictly ordered actual original sheets on every compactly contained disk of any smooth regular leaf parametrization, even when that parameter covers the same physical region repeatedly. -/
theorem BlowdownRegularAtlas.double_sheet_produces_actual_global_disk_graphs
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      HasDoubleNormalSheets s N a l S L (F 0).position →
      ∀ r>0,closedBall (0:ℂ) r⊆Ω → ∀ ε>0,∀ᶠ i in (l:Filter ℕ),
      ∃ u v:ℂ→ℝ,∃ f g:ℂ→s.carrier,ContinuousOn u (ball 0 r) ∧ ContinuousOn v (ball 0 r) ∧
        ContinuousOn f (ball 0 r) ∧ ContinuousOn g (ball 0 r) ∧ ∀ w∈ball (0:ℂ) r,
          u w<v w ∧ |u w|<ε ∧ |v w|<ε ∧
          a i • coordinateToEuclidean (s.position (f w))=X w+u w • V w ∧
          a i • coordinateToEuclidean (s.position (g w))=X w+v w • V w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom double r rp within
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let T:=fun (i:ℕ) (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  have rx (z:ℂ) (hz:z∈Ω):Injective (fderiv ℝ Y z):=(geom z hz).2
  have sx:ContDiffOn ℝ ∞ X Ω:=fun z hz=>(coordinateToEuclidean.contDiff.contDiffAt.comp z (geom z hz).1).contDiffWithinAt
  have sv:ContDiffOn ℝ ∞ V Ω:=fun z hz=>(smooth_actual_chart_unit_normal (geom z hz).1 (rx z hz)).contDiffWithinAt
  have unit (z:ℂ) (hz:z∈Ω):‖V z‖=1:=euclideanUnitChartNormal_unit (rx z hz)
  have phys (z:ℂ):X z=(F z).position:=surfaceEuclidean_toCartesian _
  have yreg (z:ℂ):(F z).position∈L \ S:=A.leaf_subset_regular reg (F z).mem_leaf
  let nv:=fun z:ℂ=>euclideanUnitChartNormal (A.patches (F z).position (yreg z)).position 0
  have sign (z:ℂ) (hz:z∈Ω):V z=nv z ∨ V z= -nv z:=A.cover_chart_normal_at_center reg F z (sf z hz) (rx z hz)
  have in0:(0:ℂ)∈Ω:=within (mem_closedBall_self rp.le)
  have injection (i:ℕ):Injective (T i):=
    (Homeomorph.smulOfNeZero (a i) (A.positive i).ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have chart (i:ℕ) (p:s.carrier):
      let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (T i ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (T i ∘ e.symm) (e p)) ∧ ∀ w,⟪fderiv ℝ (T i ∘ e.symm) (e p) w,N p⟫=0:=scaled_original_surface_smooth_normal_chart s hN_perp (A.positive i) p
  apply two_original_normal_graphs_over_compact_disk T N hN_cont injection chart op X V sx sv rp within
  · intro ε ep
    filter_upwards [A.double_sheet_gives_fixed_center_hits hN_cont hN_unit hN_perp hfiner regular hits outside (yreg 0) double ε ep] with i pts
    obtain ⟨p,q,b,c,ord,bs,cs,bq,cq⟩:=pts
    change T i p=(F 0).position+b • nv 0 at bq
    change T i q=(F 0).position+c • nv 0 at cq
    rcases sign 0 in0 with plus|minus
    · exact ⟨p,q,b,c,ord,bs,cs,by rw [phys,plus];exact bq,by rw [phys,plus];exact cq⟩
    · refine ⟨q,p,-c,-b,neg_lt_neg ord,by simpa only [abs_neg] using cs,by simpa only [abs_neg] using bs,?_,?_⟩
      · simpa only [phys,minus,neg_smul,smul_neg,neg_neg] using cq
      · simpa only [phys,minus,neg_smul,smul_neg,neg_neg] using bq
  · exact A.original_normal_seed_windows_in_leaf_parameter hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf (fun z hz=>⟨(geom z hz).1.of_le (by simp),rx z hz⟩)
  · intro z hz
    exact A.transversality_near_normal_parameter hN_unit hN_perp hfiner regular hits outside (yreg z) X V (phys z)
      ((sx.contDiffAt (op.mem_nhds hz)).continuousAt) ((sv.contDiffAt (op.mem_nhds hz)).continuousAt)
      (Filter.eventually_of_mem (op.mem_nhds hz) (fun w hw=>unit w hw)) (sign z hz)

end TwoAxisHelicoid.Paper
