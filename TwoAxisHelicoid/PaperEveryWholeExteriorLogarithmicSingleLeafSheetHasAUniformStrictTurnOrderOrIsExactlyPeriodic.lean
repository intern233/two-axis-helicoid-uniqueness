import TwoAxisHelicoid.PaperEveryFarPointOfABoundedHeightSingleLeafInAnUnmarkedBlowdownBeginsAnEntireOutwardLogarithmicHalfPlaneSheet
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The positive deck transformation of the full logarithmic exterior. -/
def exteriorLogarithmicPositiveTurn (z:{z:ℂ|0≤z.re}):{z:ℂ|0≤z.re}:=
  ⟨z.val + 2*(Real.pi:ℂ)*Complex.I,by change 0≤(z.val + 2*(Real.pi:ℂ)*Complex.I).re; rw [Complex.add_re,Complex.mul_I_re]; norm_num; exact z.2⟩

/-- A connected transverse logarithmic lift, with a real coordinate separating
coincident fibers, has one consistent full-turn order throughout its domain. -/
theorem a_connected_logarithmic_lift_has_one_global_turn_order_or_is_periodic
    {M:Type*}[TopologicalSpace M][T2Space M](p:M→ℂ)(h:M→ℝ)(hc:Continuous h)
    {U:Set M}(loc:IsLocalHomeomorphOn p U)(g:C({z:ℂ|0≤z.re},M))
    (stay:∀z,g z∈U){b:ℂ}(proj:∀z,p (g z)=Complex.exp z.val*b)
    (sep:∀x y,p x=p y → h x=h y → x=y):
    (∀z,g (exteriorLogarithmicPositiveTurn z)=g z) ∨
      (∀z,h (g z)<h (g (exteriorLogarithmicPositiveTurn z))) ∨
      (∀z,h (g (exteriorLogarithmicPositiveTurn z))<h (g z)) := by
  let D:={z:ℂ|0≤z.re}
  let _:PreconnectedSpace D:=isPreconnected_iff_preconnectedSpace.mp
    (((convex_Ici (0:ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected)
  have tc:Continuous exteriorLogarithmicPositiveTurn:=(continuous_subtype_val.add continuous_const).subtype_mk _
  let k:C(D,M):=⟨fun z=>g (exteriorLogarithmicPositiveTurn z),g.continuous.comp tc⟩
  have eq(z:D):p (k z)=p (g z):=by
    change p (g (exteriorLogarithmicPositiveTurn z))=p (g z)
    rw [proj,proj]
    change Complex.exp (z.val+2*(Real.pi:ℂ)*Complex.I)*b=_
    rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  by_cases per:∃z:D,k z=g z
  · obtain ⟨z,same⟩:=per
    exact Or.inl (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space p loc k g (fun w=>stay _) eq z same)
  have ne(z:D):h (k z)-h (g z)≠0:=fun e=>per ⟨z,sep _ _ (eq z) (sub_eq_zero.mp e)⟩
  let d:=fun z:D=>h (k z)-h (g z)
  have dc:Continuous d:=(hc.comp k.continuous).sub (hc.comp g.continuous)
  have sign:=(isPreconnected_range dc).subset_or_subset (isOpen_Iio (a:=(0:ℝ))) isOpen_Ioi
    (disjoint_left.mpr (fun x (a:x<0) (b:0<x)=>a.not_ge b.le))
    (show range d⊆Iio 0∪Ioi 0 by rintro _ ⟨z,rfl⟩;exact lt_or_gt_of_ne (ne z))
  rcases sign with low|high
  · exact Or.inr (Or.inr (fun z=>sub_neg.mp (low (mem_range_self z))))
  · exact Or.inr (Or.inl (fun z=>sub_pos.mp (high (mem_range_self z))))

/-- For any genuine central plane, all bounded single leaves have a uniform
exterior radius beyond which every outward logarithmic sheet has one strict
turn order at every radius and angle, or is exactly periodic. -/
theorem every_bounded_single_leaf_exterior_logarithmic_lift_of_an_actual_blowdown_is_periodic_or_has_one_strict_turn_order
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
    (split:∀u,‖u‖≤‖P u‖+|inner ℝ u n|){H:ℝ}(_hp:0<H):
    ∃R>0,∀y∈L \ S,R<‖P y‖ → (∀z∈A.leaf y,|inner ℝ z n|≤H) →
      (∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z) →
      ∀G:C({z:ℂ|0≤z.re},E3),(∀z,G z∈A.leaf y) → (∀z,P (G z)=Complex.exp z.val*P y) →
      (∀z,G (exteriorLogarithmicPositiveTurn z)=G z) ∨
        (∀z,inner ℝ (G z) n< inner ℝ (G (exteriorLogarithmicPositiveTurn z)) n) ∨
        (∀z,inner ℝ (G (exteriorLogarithmicPositiveTurn z)) n< inner ℝ (G z) n) := by
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s finer sh A blow regular hits outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  let R:=max 1 (max B (max (H/η) (K*H)))
  have Rp:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,Rp,?_⟩
  intro y yr far band single G whereG projection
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
  let D:={z:ℂ|0≤z.re}
  let g:D→M:=fun z=>⟨G z,whereG z⟩
  let lifted:C(D,M):=⟨g,emb.continuous_iff.mpr G.continuous⟩
  let h:=fun q:M=>inner ℝ (X q) n
  have hc:Continuous h:=by
    have hR:Continuous (fun v:E3=>inner ℝ v n):=continuous_id.inner continuous_const
    exact hR.comp emb.continuous
  have stay(z:D):lifted z∈V:=by
    change R<‖P (G z)‖
    rw [projection,norm_mul,Complex.norm_exp]
    exact far.trans_le (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp z.2))
  have sep(x y:M)(pr:P (X x)=P (X y))(ht:h x=h y):x=y:=by
    apply IntrinsicBlowdownLeaf.ext
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have ord:=split (X x-X y)
    change inner ℝ (X x) n=inner ℝ (X y) n at ht
    simpa only [map_sub,pr,sub_self,norm_zero,inner_sub_left,ht,abs_zero,add_zero] using ord
  have sign:=a_connected_logarithmic_lift_has_one_global_turn_order_or_is_periodic (fun q:M=>P (X q)) h hc loc lifted stay projection sep
  rcases sign with same | up | down
  · exact Or.inl (fun z=>congrArg X (same z))
  · exact Or.inr (Or.inl up)
  · exact Or.inr (Or.inr down)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_connected_logarithmic_lift_has_one_global_turn_order_or_is_periodic
#print axioms TwoAxisHelicoid.Paper.every_bounded_single_leaf_exterior_logarithmic_lift_of_an_actual_blowdown_is_periodic_or_has_one_strict_turn_order
