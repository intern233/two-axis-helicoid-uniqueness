import TwoAxisHelicoid.PaperAConvergingOriginalLabelCanVaryWithTheDilationIndex
import TwoAxisHelicoid.PaperJointlyVanishingDifferentialsMakeActualEndpointDifferencesVanish
import TwoAxisHelicoid.PaperActualMaterialFiberSaturatesWholeLeafClosure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Scalar observations, allowed to depend on the dilation index, retain every
finite limit throughout the closure of any regular leaf if their derivatives
vanish jointly on all actual converging material plaques of that leaf. -/
theorem vanishing_original_patch_differentials_carry_any_moving_scalar_limit_through_the_entire_leaf_closure
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x:E3}(xr:x∈P\S)(D:ℕ→s.carrier→ℝ)
    (fade:∀v∈A.leaf x,∀(Q:ActualRegularLimitPatch s a l P v),∀w∈ball (0:ℂ) (1/4096:ℝ),
      coordinateToEuclidean (Q.position w)∈A.leaf x →
      ∀ε>0,∀ᶠ k:ℕ × ℂ in ((l:Filter ℕ) ×ˢ 𝓝 w),
        DifferentiableAt ℝ (fun z=>D k.1 (Q.parameter k.1 z)) k.2 ∧
        ‖fderiv ℝ (fun z=>D k.1 (Q.parameter k.1 z)) k.2‖<ε)(u:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    (∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u)) →
    ∀y∈closure (A.leaf x),∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y) ∧
      Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u):=by
  intro X first
  let _ : Nonempty s.carrier:=by obtain ⟨q,_⟩:=first;exact ⟨q 0⟩
  let B:Set E3:={v|∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 v) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u)}
  have closed:IsClosed B:=positions_with_a_fixed_limit_of_index_dependent_observations_are_closed l finer X D u
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeaf_pathConnected xr
  let T:Set (IntrinsicBlowdownLeaf A x):={q|q.position∈B}
  have closedT:IsClosed T:=closed.preimage (A.intrinsicLeaf_position_continuous xr)
  have opened:IsOpen T:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v init
    obtain ⟨p,cv,lv⟩:=init
    have reg:=A.leaf_subset_regular xr v.mem_leaf
    obtain ⟨V,nb,kb,bdd⟩:=regular v.position reg.2
    obtain ⟨Q,base,_⟩:=paper_regular_limit_patch_along_ultrafilter s l finer a A.positive p cv nb kb bdd (hits v.position reg.1) outside
    have at0:Tendsto (fun i=>D i (Q.parameter i 0)) (l:Filter ℕ) (𝓝 u):=lv.congr' (base.mono fun i ei=>congrArg (D i) ei.symm)
    obtain ⟨t,tp,tr,_,inside⟩:=A.leaf_contains_patch_nbhd xr v.mem_leaf Q
    have sub:ball (0:ℂ) t⊆ball 0 (1/4096:ℝ):=ball_subset_ball tr
    have op:=A.intrinsicLeaf_open_patch xr Q (isOpen_ball (x:=(0:ℂ)) (ε:=t)) sub (fun z hz=>(inside z hz).1)
    apply mem_of_superset (op.mem_nhds (show v∈_ from ⟨0,mem_ball_self tp,Q.center⟩))
    rintro w ⟨z,hz,eq⟩
    change w.position∈B
    rw [←eq]
    refine ⟨fun i=>Q.parameter i z,?_,?_⟩
    · simpa only [X,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (sub hz))
    · have hd:Tendsto (fun i=>D i (Q.parameter i z)-D i (Q.parameter i 0)) (l:Filter ℕ) (𝓝 0):=by
        apply vanishing_differentials_on_a_fixed_segment_force_small_endpoint_difference (fun i z=>D i (Q.parameter i z)) (u:=0) (v:=z)
        intro w hw
        have wt: w∈ball (0:ℂ) t:=(convex_ball (0:ℂ) t).segment_subset (mem_ball_self tp) hz hw
        exact fade v.position v.mem_leaf Q w (sub wt) (inside w wt).1
      have combined:=hd.add at0
      rw [zero_add] at combined
      exact combined.congr (fun i=>sub_add_cancel _ _)
  have all:T=univ:=(show IsClopen T from ⟨closedT,opened⟩).eq_univ ⟨⟨x,A.mem_leaf_self x⟩,first⟩
  apply closure_minimal _ closed
  intro y hy
  exact (show (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)∈T from all ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vanishing_original_patch_differentials_carry_any_moving_scalar_limit_through_the_entire_leaf_closure
