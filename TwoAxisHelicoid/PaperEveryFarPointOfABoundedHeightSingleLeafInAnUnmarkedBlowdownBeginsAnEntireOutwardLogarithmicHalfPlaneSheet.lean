import TwoAxisHelicoid.PaperEveryExteriorProjectedPathFromABoundedHeightLeafOfAnArbitraryOriginalBlowdownLiftsContinuouslyInThatSameLeaf
import TwoAxisHelicoid.PaperEveryUnmarkedBlowdownHasUniformExteriorTangentTiltControlledByItsDistanceToEachParallelFlatLevel
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
import TwoAxisHelicoid.PaperOneActualProjectedLogarithmicDiskOfArbitraryFixedRadiusStartsOnEachDistantEquatorialSheet
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval

/-- Every exterior seed of a bounded-height single leaf carries one joint,
unbounded logarithmic half-plane parameter in that same leaf. It covers
all turns and all outward radii through the chosen point. -/
theorem every_bounded_height_single_leaf_of_an_arbitrary_original_blowdown_has_an_entire_outward_logarithmic_half_plane_through_every_far_seed
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0):
    ∃(n:E3)(P:E3→L[ℝ]ℂ),IsFlatBlowdownPlane A n 0 ∧ (∀u,‖P u‖≤‖u‖) ∧
      (∀u,‖u‖≤‖P u‖+|inner ℝ u n|) ∧ ∀H>0,∃R>0,∀y∈L \ S,R<‖P y‖ →
        (∀z∈A.leaf y,|inner ℝ z n|≤H) →
        (∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z) →
        ∃G:C({z:ℂ|0≤z.re},E3),G ⟨0,by simp⟩=y ∧
          ∀z:{z:ℂ|0≤z.re},G z∈A.leaf y ∧ P (G z)=Complex.exp z.val*P y := by
  obtain ⟨n,P,flat,pn,split,paths⟩:=the_entire_exterior_of_a_bounded_height_leaf_of_an_arbitrary_original_blowdown_has_continuous_path_lifting_from_every_material_seed
    s finer sh A blow regular hits outside
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s finer sh A blow regular hits outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  refine ⟨n,P,flat,pn,split,?_⟩
  intro H hp
  obtain ⟨r,rp,lift⟩:=paths H hp
  let R:=max r (max B (max (H/η) (K*H)))
  have Rp:0<R:=rp.trans_le (le_max_left _ _)
  refine ⟨R,Rp,?_⟩
  intro y yr far band single
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  have emb:=A.single_leaf_position_isEmbedding finer yr (fun z hz=>regular z hz.2) hits N nc unit orth single
  let V: Set M:={q|R<‖P (X q)‖}
  have vo:IsOpen V:=isOpen_lt continuous_const ((P.continuous.comp emb.continuous).norm)
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply A.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q vq u hu kill
    let v:=coordinateToEuclidean u
    have phys:R<‖X q‖:=lt_of_lt_of_le vq (pn _)
    have eqleaf:|inner ℝ (X q) m|≤H:=(equiv _).symm ▸ band _ q.mem_leaf
    have far':B<‖X q‖:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt phys
    have small:H/η<‖X q‖:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt phys
    have eqtilt:=tilt (X q) (A.leaf_subset_regular yr q.mem_leaf) far' (eqleaf.trans_lt (by simpa only [mul_comm η] using (div_lt_iff₀ ep).mp small)) 0 fm u hu
    rw [sub_zero] at eqtilt
    have low:‖v‖≤|inner ℝ v m|:=by rw [equiv];simpa only [show P v=0 from kill,norm_zero,zero_add] using split v
    have big:K*H<‖X q‖:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt phys
    by_contra ne
    have vp:0<‖v‖:=norm_pos_iff.mpr (fun e=>ne (by
      have eq:=congrArg (fun z:E3=>surfaceCartesianEquiv z) e
      simpa only [v,surfaceCartesian_toEuclidean,map_zero] using eq))
    have pos:=mul_lt_mul_of_pos_right big vp
    exact pos.not_ge ((mul_le_mul_of_nonneg_left low (Rp.trans phys).le).trans
      (eqtilt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eqleaf kp.le) vp.le)))
  let T:={z:ℂ|0≤z.re}
  let β:C(unitInterval×T,ℂ):=⟨fun a=>Complex.exp (((a.1:ℝ):ℂ)*(a.2:ℂ))*P y,
    by fun_prop⟩
  have here(z:T):β (0,z)=P y:=by simp [β]
  have outsideR(t:unitInterval)(z:T):R<‖β (t,z)‖:=by
    change R<‖Complex.exp (((t:ℝ):ℂ)*(z:ℂ))*P y‖
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact far.trans_le (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg t.2.1 z.2)))
  let seed:M:=⟨y,A.mem_leaf_self _⟩
  obtain ⟨G,initial,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family (fun q:M=>P (X q)) vo loc β
    (fun _=>seed) continuous_const (fun _ _ _=>True) (by
      intro z
      let b:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
      obtain ⟨g,g0,go⟩:=lift y yr band b (here z) (fun t=>(le_max_left _ _).trans_lt (outsideR t z))
      let f(t:unitInterval):M:=⟨g t,(go t).1⟩
      have fc:Continuous f:=emb.continuous_iff.mpr g.continuous
      refine ⟨⟨f,fc⟩,IntrinsicBlowdownLeaf.ext g0,?_⟩
      intro t
      have eq:P (X (f t))=β (t,z):=(go t).2
      exact ⟨show R<‖P (X (f t))‖ from eq ▸ outsideR t z,eq,trivial⟩)
  let F:C(T,E3):=⟨fun z=>X (G (1,z)),emb.continuous.comp (G.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let z0:T:=⟨0,show (0:ℝ)≤(0:ℂ).re from le_rfl⟩
  have fixed(t:unitInterval):G (t,z0)=seed:=by
    let γ:C(unitInterval,M):=⟨fun t=>G (t,z0),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have allV(w:unitInterval):γ w∈V:=(all w z0).1
    have cp(w:unitInterval):P (X (γ w))=P (X (γ 0)):=by
      change P (X (G (w,z0)))=P (X (G (0,z0)))
      rw [(all w z0).2.1,(all 0 z0).2.1,here z0]
      simp [β,z0]
    exact (a_continuous_constant_projection_path_stays_at_its_own_starting_point loc γ allV cp t).trans (initial z0)
  refine ⟨F,show X (G (1,z0))=y from (fixed 1) ▸ rfl,?_⟩
  intro z
  exact ⟨(G (1,z)).mem_leaf,by
    change P (X (G (1,z)))=Complex.exp z.val*P y
    rw [(all 1 z).2.1]
    change Complex.exp (((1:ℝ):ℂ)*(z:ℂ))*P y=_
    simp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_height_single_leaf_of_an_arbitrary_original_blowdown_has_an_entire_outward_logarithmic_half_plane_through_every_far_seed
