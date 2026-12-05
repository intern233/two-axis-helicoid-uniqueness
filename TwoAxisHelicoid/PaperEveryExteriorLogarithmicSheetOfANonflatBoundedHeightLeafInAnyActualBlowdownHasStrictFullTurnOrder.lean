import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperAContinuousProjectionWithOneExteriorSectionOnATopologicalPlaneIsProper
import TwoAxisHelicoid.PaperAFullTurnPeriodicExteriorLogarithmicLiftDescendsToAGenuineClosedExteriorProjectionSection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Above a nonflat height an actual exterior logarithmic sheet can never
close after one turn. Every turn is strictly ordered in the same direction
throughout the entire outward half-plane. -/
theorem every_bounded_leaf_at_a_nonflat_height_of_an_actual_original_blowdown_has_only_strict_full_turn_order_on_its_exterior_logarithmic_sheets
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n:E3}(flat:IsFlatBlowdownPlane A n 0)(P:E3→L[ℝ]ℂ)(pn:∀u,‖P u‖≤‖u‖)
    (split:∀u,‖u‖≤‖P u‖+|inner ℝ u n|){H:ℝ}(hp:0<H):
    ∃R>0,∀y∈L \ S,R<‖P y‖ → ¬IsFlatBlowdownPlane A n (inner ℝ y n) →
      (∀z∈A.leaf y,|inner ℝ z n|≤H) →
      ∀G:C({z:ℂ|0≤z.re},E3),(∀z,G z∈A.leaf y) → (∀z,P (G z)=Complex.exp z.val*P y) →
      (∀z,inner ℝ (G z) n< inner ℝ (G (exteriorLogarithmicPositiveTurn z)) n) ∨
        (∀z,inner ℝ (G (exteriorLogarithmicPositiveTurn z)) n< inner ℝ (G z) n) := by
  obtain ⟨r,rp,order⟩:=every_bounded_single_leaf_exterior_logarithmic_lift_of_an_actual_blowdown_is_periodic_or_has_one_strict_turn_order
    s finer sh A blow regular hits outside N nc unit orth flat P pn split hp
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s finer sh A blow regular hits outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  let R:=max r (max B (max (H/η) (K*H)))
  have Rp:0<R:=rp.trans_le (le_max_left _ _)
  refine ⟨R,Rp,?_⟩
  intro y yr far gap band G whereG projection
  obtain ⟨single,⟨w,bdy,_,absent⟩,⟨home⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s finer sh A blow regular hits outside N nc unit orth flat yr gap
  rcases order y yr ((le_max_left _ _).trans_lt far) band single G whereG projection with per|good
  · exfalso
    let M:=IntrinsicBlowdownLeaf A y
    let _:=A.intrinsicLeafTopology yr
    let _:=A.intrinsicLeaf_hausdorff yr
    let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
    have emb:=A.single_leaf_position_isEmbedding finer yr (fun z hz=>regular z hz.2) hits N nc unit orth single
    let V: Set M:={q|R<‖P (X q)‖}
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
    let g:C({z:ℂ|0≤z.re},M):=⟨fun z=>⟨G z,whereG z⟩,emb.continuous_iff.mpr G.continuous⟩
    let p:M→ℂ:=P ∘ X
    have pc:Continuous p:=P.continuous.comp emb.continuous
    have lifted(z):p (g z)=Complex.exp z.val*P y:=projection z
    obtain ⟨f,sectionEq,_⟩:=an_entire_outward_logarithmic_lift_fixed_by_one_full_turn_gives_a_continuous_closed_exterior_section p
      (norm_pos_iff.mp (Rp.trans far)) g lifted (fun z=>IntrinsicBlowdownLeaf.ext (per z))
    have prop:=on_a_topological_plane_one_open_exterior_projection_section_forces_global_properness home p pc f sectionEq (by
      intro z zbig
      let J:={w:ℂ|‖P y‖<‖w‖}
      have openJ:IsOpen J:=isOpen_lt continuous_const continuous_norm
      have subset:J⊆{w:ℂ|‖P y‖≤‖w‖}:=fun w (q:‖P y‖<‖w‖)=>(show ‖P y‖≤‖w‖ from q.le)
      have zin:z.val∈interior {w:ℂ|‖P y‖≤‖w‖}:=interior_mono subset (openJ.interior_eq.symm ▸ (show z.val∈J from zbig))
      have good:f z∈V:=by
        change R<‖p (f z)‖
        rw [sectionEq];exact far.trans zbig
      exact an_interior_point_of_a_continuous_projection_section_has_an_open_neighborhood_in_its_image p pc f sectionEq zin loc good)
    have xp:IsProperMap X:=isProperMap_of_comp_of_t2 emb.continuous P.continuous prop
    have im:range X=A.leaf y:=Set.ext fun q=>⟨fun ⟨v,e⟩=>e ▸ v.mem_leaf,fun he=>⟨⟨q,he⟩,rfl⟩⟩
    have closed:IsClosed (A.leaf y):=by rw [←im];simpa only [image_univ] using xp.isClosedMap univ isClosed_univ
    exact absent (closed.closure_eq ▸ bdy)
  · exact good
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_leaf_at_a_nonflat_height_of_an_actual_original_blowdown_has_only_strict_full_turn_order_on_its_exterior_logarithmic_sheets
