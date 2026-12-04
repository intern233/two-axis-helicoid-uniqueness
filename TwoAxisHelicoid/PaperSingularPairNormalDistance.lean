import TwoAxisHelicoid.PaperFramedTangentNormalHeight
import TwoAxisHelicoid.PaperLocalSecantGraphCriterion
import TwoAxisHelicoid.PaperSingularPairSecantLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ContDiff

/-- Every physical normal coordinate to the chosen central disk is a
bi-Lipschitz coordinate on a neighborhood in the actual singular set. -/
theorem raw_singular_pair_distance_controlled_by_tangent_normal
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V)
    {o:E3} (oz:o≠0) {R:ℝ} (Rp:0<R) (Q:RawSingularCenteredGraph A o R)
    (f:E3→L[ℝ]ℝ) (kernel:∀ v:E3,f v=0 ↔ surfaceCartesianEquiv v∈(fderiv ℝ Q.position 0).range) :
    ∃ ρ C:ℝ,0<ρ ∧ 0<C ∧ ∀ b∈S∩ball o ρ,∀ y∈S∩ball o ρ,‖y-b‖≤C*|f (y-b)| := by
  obtain ⟨c,α,cp,ap,all⟩ := raw_singular_graphs_with_uniform_forbidden_balls s a shrinks finer A blowup regular hits outside
  have sop:=mul_pos cp (norm_pos_iff.mpr oz)
  let d:=c*‖o‖/2
  have dp : 0<d := half_pos sop
  have test (p y:ℕ→E3) (pin:∀ n,p n∈S) (yin:∀ n,y n∈S)
      (pc:Tendsto p atTop (𝓝 o)) (yc:Tendsto y atTop (𝓝 o)) (ne:∀ n,y n≠p n)
      (v:E3) (unit:‖v‖=1) (vl:Tendsto (fun n=>‖y n-p n‖⁻¹ • (y n-p n)) atTop (𝓝 v)) : f v≠0 := by
    intro zero
    have event := (pc.norm.const_mul c).eventually (isOpen_Ioi.mem_nhds (show d<c*‖o‖ by dsimp [d];linarith))
    obtain ⟨N,tail⟩ := eventually_atTop.mp event
    let σ (n:ℕ):=n+N
    have seq : Tendsto σ atTop atTop := tendsto_add_atTop_nat N
    have pos n : d<c*‖p (σ n)‖ := tail _ (Nat.le_add_left _ _)
    have nz n : p (σ n)≠0 := by
      intro h
      have hp:=pos n
      rw [h,norm_zero,mul_zero] at hp
      exact (not_lt_of_ge dp.le) hp
    choose r P lo _hi voids using fun n=>all _ (pin (σ n)) (nz n)
    let t n:=‖y (σ n)-p (σ n)‖
    have tp n : 0<t n := norm_pos_iff.mpr (sub_ne_zero.mpr (ne _))
    have tl : Tendsto t atTop (𝓝 0) := by
      simpa only [t,Function.comp_apply,sub_self,norm_zero] using ((yc.comp seq).sub (pc.comp seq)).norm
    have vn:v≠0 := norm_ne_zero_iff.mp (by rw [unit];norm_num)
    exact raw_moving_singular_secants_cannot_limit_to_leaf_tangent finer A regular (pc.comp seq)
      (fun n=>yin (σ n)) Rp dp ap Q (fun n=>(pos n).le.trans (lo n)) P voids tp tl vn
      (vl.comp seq) ((kernel v).mp zero)
  obtain ⟨ρ,C,rp,Cp,estimate⟩ := local_secant_graph_of_transverse_limits o f test
  exact ⟨ρ,C,rp,Cp,estimate⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_pair_distance_controlled_by_tangent_normal
