import TwoAxisHelicoid.PaperSpinTransportedRegularCircle
import TwoAxisHelicoid.PaperSmoothRegularParallelSpin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CollarDeformation
open scoped Topology ContDiff Manifold SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_value_invariant_under_height_translation (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞)
    (fixed : ∀ p∈T.source,(T p).2=p.2) (u : SpinEmbeddedCircle Y) (s:ℝ)
    (zero : ∀q,T (u.curve.map q,0)=(u.curve.map q,0))
    (band : ∀ q t,|t|≤|s| → (u.curve.map q,t)∈T.source) :
    (spinTransportedEmbeddedCircle T fixed u s (fun q=>band q s le_rfl)).curve.spinValue E μ sq=u.curve.spinValue E μ sq := by
  let rad (r:ℝ) := s*Real.smoothTransition r
  have sr : ContDiff ℝ ∞ rad := contDiff_const.mul Real.smoothTransition.contDiff
  have small (r:ℝ) : |rad r|≤|s| := by
    change |s*Real.smoothTransition r| ≤ |s|
    rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg r)]
    exact mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one r)
  let G : C(ℝ × OrientationCircle,Y) := ⟨fun p=>(T (u.curve.map p.2,rad p.1)).1,
    continuous_fst.comp (T.toOpenPartialHomeomorph.continuousOn.comp_continuous
      ((u.curve.map.continuous.comp continuous_snd).prodMk (sr.continuous.comp continuous_fst))
      (fun p=>band _ _ (small _)))⟩
  have cg : smoothSpinFamily G := by
    intro p
    have cp := band (p.2:OrientationCircle) _ (small p.1)
    have st := ((T.contMDiffOn_toFun _ cp).contMDiffAt (T.open_source.mem_nhds cp)).of_le (show (1:WithTop ℕ∞)≤∞ by simp)
    have us := (u.smooth (p.2)).of_le (show (1:WithTop ℕ∞)≤∞ by simp)
    have south := us.comp p contDiff_snd.contMDiff.contMDiffAt
    have north : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ) 1 (fun p:ℝ × ℝ=>rad p.1) p := (sr.comp contDiff_fst).contMDiff.contMDiffAt.of_le (by simp)
    exact (st.comp p (south.prodMk north)).fst
  have regular (r:unitInterval) (t:ℝ) : surfaceCurveVelocity (spinHomotopySlice G r.1) t≠0 :=
    (spinTransportedEmbeddedCircle T fixed u (rad r.1) (fun q=>band q _ (small _))).curve.regular t
  have keep := surfaceCurveSpinValue_regular_homotopy E μ sq G cg regular
  have left : spinHomotopySlice G (0:unitInterval).1=u.curve.map := by
    ext1 q
    change (T (u.curve.map q,s*Real.smoothTransition 0)).1=_
    rw [Real.smoothTransition.zero,mul_zero,zero]
  have right : spinHomotopySlice G (1:unitInterval).1=(spinTransportedEmbeddedCircle T fixed u s (fun q=>band q s le_rfl)).curve.map := by
    ext1 q
    change (T (u.curve.map q,s*Real.smoothTransition 1)).1=(T (u.curve.map q,s)).1
    rw [Real.smoothTransition.one,mul_one]
  simp only [left,right] at keep
  exact keep.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_value_invariant_under_height_translation
