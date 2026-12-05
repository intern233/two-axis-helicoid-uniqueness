import TwoAxisHelicoid.PaperBetweenEitherTwoFacesOfAnyBoundedNonflatLeafOfAnUnmarkedOriginalBlowdownTheActualMaterialConjugateDifferencesAreDenseInTheRealLine
import TwoAxisHelicoid.PaperEveryNonemptyTrueCurvatureSetContainsTheCoreAndEveryGenuineFlatPlaneIsTheClosureOfItsSingleRegularLeaf
import TwoAxisHelicoid.PaperOriginalConjugateHeightsPropagateAcrossTheCentralPuncturedPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Each prescribed real unreferenced difference occurs at each pair
of prescribed spatial points of either two genuine gap faces, including
pairs of identical singular points. -/
theorem every_real_original_companion_height_difference_is_realized_at_every_prescribed_pair_of_points_of_either_two_faces_of_any_bounded_nonflat_leaf
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    ∃u∈S,∃v∈S,IsFlatBlowdownPlane A n (inner ℝ u n) ∧ IsFlatBlowdownPlane A n (inner ℝ v n) ∧
      inner ℝ y n∈Ioo (inner ℝ u n) (inner ℝ v n) ∧
      (∀c∈Ioo (inner ℝ u n) (inner ℝ v n),¬IsFlatBlowdownPlane A n c) ∧
      ∀x:E3,inner ℝ x n=inner ℝ u n ∨ inner ℝ x n=inner ℝ v n →
        ∀z:E3,inner ℝ z n=inner ℝ u n ∨ inner ℝ z n=inner ℝ v n →
          ∀t:ℝ,∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x) ∧
            Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 z) ∧
            Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
  obtain ⟨u,su,v,sv,fu,fv,mid,miss,dense⟩:=actual_unreferenced_material_end_companion_differences_between_any_two_faces_of_a_bounded_nonflat_leaf_of_any_unmarked_blowdown_are_dense_in_the_entire_real_line
    s finer sh A blow regular hits outside central yr gap bound K Y R ck rc ru ro companion
  have origin:=any_nonempty_genuine_curvature_set_of_an_unmarked_original_blowdown_contains_the_collapsed_core s A.positive sh ⟨u,su⟩ blow regular
  let X:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  let V:=fun j (p:s.carrier)=>inner ℝ n (a j • coordinateToEuclidean (Y p))
  have obs(j:ℕ)(p b:s.carrier):inner ℝ (a j • coordinateToEuclidean (Y p)-a j • coordinateToEuclidean (Y b)) n=V j p-V j b:=by
    rw [inner_sub_left]
    exact congrArg₂ (fun x y:ℝ=>x-y) (real_inner_comm n _) (real_inner_comm n _)
  have move(c:ℝ)(flat:IsFlatBlowdownPlane A n c)(q:E3)(qr:q∈L \ S)(qc:inner ℝ q n=c)(x:E3)(xc:inner ℝ x n=c)
      (b:ℕ→s.carrier)(t:ℝ)(p:ℕ→s.carrier)(cp:Tendsto (fun j=>X j (p j)) (l:Filter ℕ) (𝓝 q))
      (cv:Tendsto (fun j=>V j (p j)-V j (b j)) (l:Filter ℕ) (𝓝 t)):
      ∃w:ℕ→s.carrier,Tendsto (fun j=>X j (w j)) (l:Filter ℕ) (𝓝 x) ∧
        Tendsto (fun j=>V j (w j)-V j (b j)) (l:Filter ℕ) (𝓝 t):=by
    obtain ⟨leaf,cl⟩:=every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s finer sh A blow regular hits outside flat qr qc
    exact original_moving_conjugate_heights_propagate_on_a_regular_flat_leaf_away_from_the_core s finer (sh.mono_left finer) A regular hits outside ck Y R ru ro companion origin flat qr
      (fun w hw=>(leaf ▸ hw : w∈{z:E3|inner ℝ z n=c}\S).1) (fun i=>V i (b i)) t ⟨p,cp,cv⟩ x (cl ▸ xc)
  have F(c:ℝ)(fc:c=inner ℝ u n ∨ c=inner ℝ v n):IsFlatBlowdownPlane A n c:=by rcases fc with rfl|rfl;exact fu;exact fv
  refine ⟨u,su,v,sv,fu,fv,mid,miss,?_⟩
  intro x fx z fz t
  let G:=fun j (b:s.carrier × s.carrier)=>(X j b.1,X j b.2,V j b.1-V j b.2)
  obtain ⟨seeds,_⟩:=local_set_hits_have_full_converging_selection _ (hits y yr.1)
  let _:Nonempty s.carrier:=⟨seeds 0⟩
  let C:Set (E3 × E3 × ℝ):={x|∃b:ℕ→s.carrier × s.carrier,Tendsto (fun j=>G j (b j)) (l:Filter ℕ) (𝓝 x)}
  have closed:IsClosed ((fun r:ℝ=>(x,z,r)) ⁻¹' C):=(all_same_filter_material_selection_limits_are_closed l finer G).preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have all:t∈closure ((fun r:ℝ=>(x,z,r)) ⁻¹' C):=by
    apply Metric.mem_closure_iff.mpr
    intro d dp
    obtain ⟨b,bt,q,qr,r,rr,qx,rz,p,p',cp,cp',cv⟩:=dense _ fx _ fz t d dp
    have hd:Tendsto (fun j=>V j (p j)-V j (p' j)) (l:Filter ℕ) (𝓝 b):=by simpa only [obs] using cv
    obtain ⟨f,hf,vf⟩:=move _ (F _ fx) q qr qx x rfl p' b p cp hd
    have rev:Tendsto (fun j=>V j (p' j)-V j (f j)) (l:Filter ℕ) (𝓝 (-b)):=by simpa only [neg_sub] using vf.neg
    obtain ⟨g,hg,vg⟩:=move _ (F _ fz) r rr rz z rfl f (-b) p' cp' rev
    have back:Tendsto (fun j=>V j (f j)-V j (g j)) (l:Filter ℕ) (𝓝 b):=by simpa only [neg_sub,neg_neg] using vg.neg
    refine ⟨b,⟨fun j=>(f j,g j),hf.prodMk_nhds (hg.prodMk_nhds back)⟩,?_⟩
    simpa only [Real.dist_eq,abs_sub_comm] using bt
  obtain ⟨b,hb⟩:=closed.closure_eq ▸ all
  obtain ⟨hf,hg⟩:=(Prod.tendsto_iff _ _).mp hb
  obtain ⟨hx,hd⟩:=(Prod.tendsto_iff _ _).mp hg
  refine ⟨fun j=>(b j).1,fun j=>(b j).2,hf,hx,?_⟩
  simpa only [obs] using hd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_real_original_companion_height_difference_is_realized_at_every_prescribed_pair_of_points_of_either_two_faces_of_any_bounded_nonflat_leaf
