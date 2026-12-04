import TwoAxisHelicoid.PaperLipschitzSameFilterCompactness
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology
open scoped Topology NNReal

/-- Equi-Lipschitz physical paths in the actual images with endpoints
to arbitrary accuracy yield a path with the specified exact endpoints
in the original limiting support. A uniform positive height lower bound
passes to the limit at every parameter value. -/
theorem original_positive_lipschitz_path_same_filter_limit {M:Type*}
    (X:ℕ→M→E3)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(L:Set E3)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:M,X j p∉V)
    (H:E3→ℝ)(hc:Continuous H)(x y:E3)(K:ℝ≥0)(δ:ℝ)
    (approx:∀ε:ℝ,0<ε→∃ᶠ j in (l:Filter ℕ),∃γ:unitInterval→E3,LipschitzWith K γ ∧
      dist (γ 0) x<ε ∧ dist (γ 1) y<ε ∧ ∀t,γ t∈range (X j) ∧ δ≤H (γ t)):
    ∃γ:unitInterval→E3,LipschitzWith K γ ∧ γ 0=x ∧ γ 1=y ∧ ∀t,γ t∈L ∧ δ≤H (γ t):=by
  classical
  let e(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have ep(k:ℕ):0<e k:=by dsimp [e];positivity
  have small(k:ℕ):e k≤1:=by
    dsimp [e]
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  let P(k j:ℕ):=∃γ:unitInterval→E3,LipschitzWith K γ ∧ dist (γ 0) x<e k ∧
    dist (γ 1) y<e k ∧ ∀t,γ t∈range (X j) ∧ δ≤H (γ t)
  obtain ⟨k,far,event⟩:=diverging_diagonal_of_eventually_each finer P
    (fun k=>Ultrafilter.frequently_iff_eventually.mp (approx _ (ep k)))
  let pick(j:ℕ):unitInterval→E3:=if h:P (k j) j then h.choose else fun _=>0
  have found(j:ℕ)(hj:P (k j) j):LipschitzWith K (pick j) ∧ dist (pick j 0) x<e (k j) ∧
      dist (pick j 1) y<e (k j) ∧ ∀t,pick j t∈range (X j) ∧ δ≤H (pick j t):=by
    simpa only [pick,dite_eq_left hj] using hj.choose_spec
  have lip(j:ℕ):LipschitzWith K (pick j):=by
    by_cases hj:P (k j) j
    · exact (found j hj).1
    · simpa only [pick,dite_eq_right hj] using ((LipschitzWith.const (0:E3)).weaken (show (0:ℝ≥0)≤K from bot_le))
  have bound(j:ℕ)(t:unitInterval):‖pick j t‖≤(K:ℝ)+1+‖x‖:=by
    by_cases hj:P (k j) j
    · have near:=((found j hj).2.1).le.trans (small _)
      have speed:dist (pick j t) (pick j 0)≤(K:ℝ):=by
        have b:=(lip j).dist_le_mul t 0
        have td:dist t (0:unitInterval)≤1:=by
          change dist (t:ℝ) 0≤1
          rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1];exact t.property.2
        exact b.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left td K.coe_nonneg)
      have close:=dist_triangle (pick j t) (pick j 0) x
      have norm:=dist_triangle (pick j t) x 0
      rw [dist_zero_right,dist_zero_right] at norm
      linarith
    · simp only [pick,dite_eq_right hj,norm_zero]
      positivity
  obtain ⟨γ,unif,lg⟩:=bounded_lipschitz_uniform_ultralimit l pick lip bound
  have eel:Tendsto (fun j=>e (k j)) (l:Filter ℕ) (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp far
  have endpoint(a:unitInterval)(z:E3)(hm:∀ᶠ j in (l:Filter ℕ),dist (pick j a) z≤e (k j)):γ a=z:=
    tendsto_nhds_unique (unif.tendsto_at a) (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _=>dist_nonneg) hm eel))
  refine ⟨γ,lg,endpoint 0 x (event.mono fun j hj=>(found j hj).2.1.le),
    endpoint 1 y (event.mono fun j hj=>(found j hj).2.2.1.le),?_⟩
  intro t
  have cv:=unif.tendsto_at t
  have data:=event.mono (fun j hj=>(found j hj).2.2.2 t)
  refine ⟨?_,ge_of_tendsto (hc.continuousAt.tendsto.comp cv) (data.mono fun _ h=>h.2)⟩
  by_contra miss
  obtain ⟨V,nb,off⟩:=outside (γ t) miss
  obtain ⟨j,there,inside,no⟩:=(data.and ((cv.eventually nb).and (finer off))).exists
  obtain ⟨p,same⟩:=there.1
  exact no p (same ▸ inside)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_positive_lipschitz_path_same_filter_limit
