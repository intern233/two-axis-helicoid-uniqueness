import TwoAxisHelicoid.PaperFramedTangentNormalHeight
import TwoAxisHelicoid.PaperLocalSecantGraphCriterion
import TwoAxisHelicoid.PaperSingularPairSecantLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ContDiff

/-- Every nonzero singular point of a raw blowdown has an ambient ball
where one fixed linear coordinate separates every pair of singular
points and the inverse projection is Lipschitz. -/
theorem raw_singular_set_single_local_lipschitz_projection
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ (f:E3→L[ℝ]ℝ) (ρ C:ℝ),0<ρ ∧ 0<C ∧ f≠0 ∧ Set.InjOn f (S∩ball o ρ) ∧
      ∀ x∈S∩ball o ρ,∀ y∈S∩ball o ρ,‖y-x‖≤C*|f (y-x)| := by
  obtain ⟨c,α,cp,ap,all⟩ := raw_singular_graphs_with_uniform_forbidden_balls s a shrinks finer A blowup regular hits outside
  obtain ⟨R,Q,clo,_,_⟩ := all o so oz
  have sop:=mul_pos cp (norm_pos_iff.mpr oz)
  have Rp:=sop.trans_le clo
  obtain ⟨f,kernel⟩ := Q.exists_tangent_normal_coordinate Rp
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
  have nonzero : f≠0 := by
    intro h
    have onto : Function.Surjective (fderiv ℝ Q.position 0) := by
      intro v
      have m := (kernel (coordinateToEuclidean v)).mp (by rw [h];rfl)
      rwa [surfaceCartesian_toEuclidean] at m
    have dim := LinearMap.finrank_le_finrank_of_surjective (f:=(fderiv ℝ Q.position 0).toLinearMap) onto
    norm_num at dim
  refine ⟨f,ρ,C,rp,Cp,nonzero,?_,estimate⟩
  intro x hx y hy eq
  have e:=estimate y hy x hx
  rw [map_sub,eq,sub_self,abs_zero,mul_zero] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_set_single_local_lipschitz_projection
