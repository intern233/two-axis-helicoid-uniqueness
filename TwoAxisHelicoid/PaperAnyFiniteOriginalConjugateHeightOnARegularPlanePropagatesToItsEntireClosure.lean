import TwoAxisHelicoid.PaperFlatUnorientedNormalsAnnihilateTheOriginalConjugateHeightDifferential
import TwoAxisHelicoid.PaperJointlyVanishingDifferentialsMakeActualEndpointDifferencesVanish
import TwoAxisHelicoid.PaperAConvergingOriginalLabelCanVaryWithTheDilationIndex
import TwoAxisHelicoid.PaperActualMaterialFiberSaturatesWholeLeafClosure
import TwoAxisHelicoid.PaperFlatRegularPointsControlAllNearbyBlowdownLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- The original moving scalar conjugate, with any choice of scale-dependent
additive constants, carries each finite attained value through every regular
plaque of a flat level, and to every spatial point in the closure of the leaf. -/
theorem original_axial_conjugate_values_saturate_the_closure_of_a_flat_leaf
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (sh:Tendsto a (l:Filter ℕ) (𝓝 0)){S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (unit:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v = -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ =
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {m:E3}{c:ℝ}(nz:c≠0)(flat:IsFlatBlowdownPlane A m c)
    {x:E3}(xr:x∈P\S)(level:∀y∈A.leaf x,inner ℝ y m=c)(b:ℕ→ℝ)(u:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let D:=fun i (p:s.carrier)=>inner ℝ m (a i • coordinateToEuclidean (Y p))-b i
    (∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u)) →
    ∀y∈closure (A.leaf x),∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y) ∧
      Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u):=by
  intro X D first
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
    · let F:=fun i w=>inner ℝ m (a i • coordinateToEuclidean (Y (Q.parameter i w)))
      have hdiff:Tendsto (fun i=>F i z-F i 0) (l:Filter ℕ) (𝓝 0):=by
        apply vanishing_differentials_on_a_fixed_segment_force_small_endpoint_difference
        intro w hw
        have wt: w∈ball (0:ℂ) t:=(convex_ball (0:ℂ) t).segment_subset (mem_ball_self tp) hz hw
        let y:=coordinateToEuclidean (Q.position w)
        have yl:y∈A.leaf x:=(inside w wt).1
        have yr:=A.leaf_subset_regular xr yl
        have yy:inner ℝ y m=c:=level y yl
        have away:y≠0:=fun e=>nz (by rw [←yy,e,inner_zero_left])
        apply flat_unoriented_normals_force_joint_decay_of_original_conjugate_height_gradient Q (sub wt) sh A.positive away ck Y R law m
        intro ε ep
        let n:=euclideanUnitChartNormal (A.patches y yr).position 0
        have sg:m=n ∨ m= -n:=A.given_normal_eq_chart_sign yr flat.1 (flat.2.2.2 y yr yy y (A.mem_leaf_self y))
        obtain ⟨ρ,rp,control⟩:=raw_uniform_nearby_unoriented_normals finer A yr regular hits outside (coordinateToEuclidean ∘ R) unit orth ep
        refine ⟨ρ,rp,control.mono ?_⟩
        intro i hi q near
        have sgn:=hi q near
        rcases sg with e|e
        · rw [e];exact sgn
        · rw [e,sub_neg_eq_add,←sub_eq_add_neg];exact sgn.symm
      have combined:=hdiff.add at0
      rw [zero_add] at combined
      exact combined.congr (fun i=>by change (F i z-F i 0)+(F i 0-b i)=F i z-b i;ring)
  have all:T=univ:=(show IsClopen T from ⟨closedT,opened⟩).eq_univ ⟨⟨x,A.mem_leaf_self x⟩,first⟩
  apply closure_minimal _ closed
  intro y hy
  exact (show (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)∈T from all ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_axial_conjugate_values_saturate_the_closure_of_a_flat_leaf
