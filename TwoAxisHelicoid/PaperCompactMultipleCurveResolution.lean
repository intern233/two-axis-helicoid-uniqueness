import TwoAxisHelicoid.PaperCrossingAxesAvoidance
import TwoAxisHelicoid.PaperCrossingEmbeddingCriterion

/-! Embedded original loops and avoidance of their global compact exteriors. -/
noncomputable section
namespace TwoAxisHelicoid.Paper.CompactCrossing
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2300000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
private theorem crossingChart_smooth_at (y : Y) {w : Y} (h : w∈(chartAt ℂ y).source) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (chartAt ℂ y) w := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) y) h)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le (by simp)⟩

private theorem crossingChartInverse_smooth_at (y : Y) {z : ℂ} (h : z∈(chartAt ℂ y).target) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (chartAt ℂ y).symm z := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) y) h)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le (by simp)⟩


private theorem liftResolution {u v : ℝ → Y} {W : Set Y}
    (R : LocalOrientedCrossingResolution (chartAt ℂ (u 0) ∘ u) (chartAt ℂ (u 0) ∘ v)
      ((chartAt ℂ (u 0)).target ∩ (chartAt ℂ (u 0)).symm ⁻¹' W))
    (old : ∀ s∈Icc (-2*R.scale) (2*R.scale),
      u s∈(chartAt ℂ (u 0)).source ∧ v s∈(chartAt ℂ (u 0)).source) :
    ∃ S : SurfaceCrossingResolution u v W,S.scale=R.scale ∧
      (∀ t,S.first t=(chartAt ℂ (u 0)).symm (R.first t)) ∧
      ∀ t,S.second t=(chartAt ℂ (u 0)).symm (R.second t) := by
  let e := chartAt ℂ (u 0)
  let N := e.target ∩ e.symm ⁻¹' W
  let U := u ⁻¹' e.source
  let V := v ⁻¹' e.source
  have sr := R.scale_pos
  have ml {t : ℝ} (ht : t∈Icc (-1:ℝ) 0) : R.scale*(t-1)∈U∩V :=
    old _ ⟨by nlinarith [mul_nonneg sr.le (show 0≤t+1 by linarith [ht.1])],by nlinarith [mul_nonneg sr.le (show 0≤-t by linarith [ht.2])]⟩
  have mr {t : ℝ} (ht : t∈Icc (1:ℝ) 2) : R.scale*t∈U∩V :=
    old _ ⟨by nlinarith [mul_nonneg sr.le (show 0≤t by linarith [ht.1])],by nlinarith [mul_nonneg sr.le (show 0≤2-t by linarith [ht.2])]⟩
  let lift := fun (g : ℝ → ℂ) => e.symm ∘ g
  let C := crossingTangentCone (deriv (e ∘ u) 0) (deriv (e ∘ v) 0)
  have verified (g : ℝ → ℂ) (t : ℝ) (hs : ContDiffAt ℝ ∞ g t)
      (hin : g t∈N) (hvel : deriv g t∈C) :
      ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (lift g) t ∧ lift g t∈W ∧
      lift g t∈e.source ∧ deriv (e ∘ lift g) t∈C := by
    have eq : e ∘ lift g =ᶠ[𝓝 t] g := by
      filter_upwards [hs.continuousAt (e.open_target.mem_nhds hin.1)] with s hs'
      exact e.right_inv hs'
    exact ⟨(crossingChartInverse_smooth_at (u 0) hin.1).comp t hs.contMDiffAt,
      hin.2,e.map_target hin.1,eq.deriv_eq.symm ▸ hvel⟩
  have p₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) :=
    verified R.first t (R.first_smooth t ht) (R.first_neighborhood t ht) (R.first_cone t ht)
  have p₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) :=
    verified R.second t (R.second_smooth t ht) (R.second_neighborhood t ht) (R.second_cone t ht)
  have recover (g : ℝ → ℂ) (s : ℝ) (h : g s∈N) : e (lift g s)=g s := e.right_inv h.1
  have inj (g : ℝ → ℂ) (mem : ∀ s∈Icc (-1:ℝ) 2,g s∈N) (hi : InjOn g (Icc (-1:ℝ) 2)) :
      InjOn (lift g) (Icc (-1:ℝ) 2) := by
    intro s hs t ht h
    exact hi hs ht ((recover g s (mem s hs)).symm.trans ((congrArg e h).trans (recover g t (mem t ht))))
  refine ⟨⟨R.scale,sr,lift R.first,lift R.second,?_,?_,?_,?_,
    fun t h=>(p₁ t h).1,fun t h=>(p₂ t h).1,fun t h=>(p₁ t h).2.1,fun t h=>(p₂ t h).2.1,
    fun t h=>(p₁ t h).2.2.1,fun t h=>(p₂ t h).2.2.1,fun t h=>(p₁ t h).2.2.2,fun t h=>(p₂ t h).2.2.2,
    inj _ R.first_neighborhood R.first_injective,inj _ R.second_neighborhood R.second_injective,?_⟩,rfl,fun _=>rfl,fun _=>rfl⟩
  · intro t ht; change e.symm (R.first t)=_; rw [R.first_left t ht.2]; exact e.left_inv (ml ht).1
  · intro t ht; change e.symm (R.first t)=_; rw [R.first_right t ht.1]; exact e.left_inv (mr ht).2
  · intro t ht; change e.symm (R.second t)=_; rw [R.second_left t ht.2]; exact e.left_inv (ml ht).2
  · intro t ht; change e.symm (R.second t)=_; rw [R.second_right t ht.1]; exact e.left_inv (mr ht).1
  · apply Set.disjoint_left.mpr
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,heq⟩
    have eq := (recover R.second t (R.second_neighborhood t ht)).symm.trans
      ((congrArg e heq).trans (recover R.first s (R.first_neighborhood s hs)))
    exact Set.disjoint_left.mp R.disjoint ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩


private def inLargerOpen {u v : ℝ → Y} {W N : Set Y} (inc : N⊆W) (R : SurfaceCrossingResolution u v N) :
    SurfaceCrossingResolution u v W :=
  ⟨R.scale,R.scale_pos,R.first,R.second,R.first_left,R.first_right,R.second_left,R.second_right,R.first_smooth,R.second_smooth,
    fun t h=>inc (R.first_in t h),fun t h=>inc (R.second_in t h),R.first_chart,R.second_chart,R.first_velocity,R.second_velocity,
    R.first_injective,R.second_injective,R.disjoint⟩

/-- All remaining pieces of a compact source avoid the open smoothed arcs when the
crossing has exactly its two specified preimages. This also applies to a self-crossing
or to two branches of a nonembedded finite collection of loops. -/
theorem compact_source_two_branch_resolution {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space Y]
    (A : C(X,Y)) (i j : ℝ→X) (opArcs : ∀ ε>0,IsOpen (i '' Ioo (-ε) ε ∪ j '' Ioo (-ε) ε))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ i)) (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ j))
    (cross : A (i 0)=A (j 0)) (fiber : ∀ x,A x=A (i 0) → x=i 0 ∨ x=j 0)
    (W : TopologicalSpace.Opens Y) (cw : A (i 0)∈W) (upper : ℝ) (up : 0<upper) :
    let f := A ∘ i
    let g := A ∘ j
    let c := chartAt ℂ (f 0)
    crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ g) 0)≠0 →
    ∃ R : SurfaceCrossingResolution f g W,R.scale<upper ∧
      ∀ t∈Ioo (-1:ℝ) 2,∀ x,x∉i '' Ioo (-2*R.scale) (2*R.scale) ∪ j '' Ioo (-2*R.scale) (2*R.scale) →
        R.first t≠A x ∧ R.second t≠A x := by
  intro f g c transverse
  let U := f ⁻¹' c.source
  let V := g ⁻¹' c.source
  have ou : IsOpen U := c.open_source.preimage hu.continuous
  have ov : IsOpen V := c.open_source.preimage hv.continuous
  have zu : (0:ℝ)∈U := mem_chart_source ℂ (f 0)
  have zv : (0:ℝ)∈V := by change g 0∈c.source;rw [←show f 0=g 0 from cross];exact zu
  have su : ContDiffOn ℝ ∞ (c ∘ f) U := fun t ht=>
    ((crossingChart_smooth_at (f 0) ht).comp t (hu t)).contDiffAt.contDiffWithinAt
  have sv : ContDiffOn ℝ ∞ (c ∘ g) V := fun t ht=>
    ((crossingChart_smooth_at (f 0) ht).comp t (hv t)).contDiffAt.contDiffWithinAt
  have cx : (c ∘ f) 0=(c ∘ g) 0 := congrArg c cross
  obtain ⟨r,e,rp,src,he,_,_,_,_⟩ := transverse_curve_germs_simultaneous_chart ou ov zu zv su sv univ univ_mem cx transverse
  have inj : InjOn (crossingCoordinateMap (c ∘ f) (c ∘ g)) (ball 0 r) := by
    intro a ha b hb h
    exact e.injOn (src ha) (src hb) ((he _).trans (h.trans (he _).symm))
  obtain ⟨r₀,rp₀,times⟩ := Metric.mem_nhds_iff.mp ((ou.inter ov).mem_nhds (show (0:ℝ)∈U∩V from ⟨zu,zv⟩))
  let ε := min (r/2) (r₀/2)
  have ep : 0<ε := lt_min (half_pos rp) (half_pos rp₀)
  have er : ε<r := (min_le_left _ _).trans_lt (half_lt_self rp)
  have er₀ : ε<r₀ := (min_le_right _ _).trans_lt (half_lt_self rp₀)
  let near := i '' Ioo (-ε) ε ∪ j '' Ioo (-ε) ε
  have nc : IsClosed (A '' nearᶜ) := ((opArcs ε ep).isClosed_compl.isCompact.image A.continuous).isClosed
  let W' : TopologicalSpace.Opens Y := ⟨(W:Set Y) ∩ (A '' nearᶜ)ᶜ,W.isOpen.inter nc.isOpen_compl⟩
  have zz : (0:ℝ)∈Ioo (-ε) ε := ⟨neg_lt_zero.mpr ep,ep⟩
  have zW : f 0∈W' := by
    refine ⟨cw,?_⟩
    rintro ⟨x,hx,eq⟩
    rcases fiber x eq with h|h
    · exact hx (Or.inl ⟨0,zz,h.symm⟩)
    · exact hx (Or.inr ⟨0,zz,h.symm⟩)
  let D := c.target ∩ c.symm ⁻¹' (W':Set Y)
  have od : IsOpen D := c.isOpen_inter_preimage_symm W'.isOpen
  have cd : c (f 0)∈D := ⟨c.map_source zu,by change c.symm (c (f 0))∈W';rwa [c.left_inv zu]⟩
  obtain ⟨R,cut,sep⟩ := CrossingAvoidance.transverse_resolution_avoids_retained_germs ou ov zu zv su sv D (od.mem_nhds cd)
    cx transverse rp inj (min upper (ε/3)) (lt_min up (by positivity))
  have se := cut.trans_le (min_le_right _ _)
  have loc (s : ℝ) (h : s∈Icc (-2*R.scale) (2*R.scale)) : s∈U∩V := by
    apply times;rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith [h.1,h.2]
  obtain ⟨S,sz,ff,ss⟩ := liftResolution (u:=f) (v:=g) (W:=(W':Set Y)) R loc
  refine ⟨inLargerOpen (show (W':Set Y)⊆W from fun x hx=>hx.1) S,sz ▸ cut.trans_le (min_le_left _ _),?_⟩
  intro t ht x hx
  change x∉i '' Ioo (-2*S.scale) (2*S.scale) ∪ j '' Ioo (-2*S.scale) (2*S.scale) at hx
  rw [sz] at hx
  change S.first t≠A x ∧ S.second t≠A x
  have tc := Ioo_subset_Icc_self ht
  by_cases middle : x∈near
  · have fc : c (S.first t)=R.first t := (congrArg c (ff _)).trans (c.right_inv (R.first_neighborhood t tc).1)
    have sc : c (S.second t)=R.second t := (congrArg c (ss _)).trans (c.right_inv (R.second_neighborhood t tc).1)
    rcases middle with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · have low : 2*R.scale≤|q| := le_of_not_gt (fun p=>hx (Or.inl ⟨q,⟨by linarith [(abs_lt.mp p).1], (abs_lt.mp p).2⟩,rfl⟩))
      obtain ⟨a,_,b,_⟩ := sep t ht q low ((abs_lt.mpr hq).trans er)
      exact ⟨fun v=>a (fc.symm.trans (congrArg c v)), fun v=>b (sc.symm.trans (congrArg c v))⟩
    · have low : 2*R.scale≤|q| := le_of_not_gt (fun p=>hx (Or.inr ⟨q,⟨by linarith [(abs_lt.mp p).1], (abs_lt.mp p).2⟩,rfl⟩))
      obtain ⟨_,a,_,b⟩ := sep t ht q low ((abs_lt.mpr hq).trans er)
      exact ⟨fun v=>a (fc.symm.trans (congrArg c v)), fun v=>b (sc.symm.trans (congrArg c v))⟩
  · have outside : A x∈A '' nearᶜ := ⟨x,middle,rfl⟩
    exact ⟨fun v=>(S.first_in t tc).2 (v.symm ▸ outside),fun v=>(S.second_in t tc).2 (v.symm ▸ outside)⟩

end TwoAxisHelicoid.Paper.CompactCrossing
