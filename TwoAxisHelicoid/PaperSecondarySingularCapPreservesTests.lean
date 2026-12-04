import TwoAxisHelicoid.PaperRawPositiveLeafUniformPhysicalPaths
import TwoAxisHelicoid.PaperSecondaryEquatorPolarSingularities
import TwoAxisHelicoid.PaperSecondaryNormalizedPathObstruction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- The secondary singular blowdown forced by escaping positive marks
may retain any prescribed eventual original-sample tests on its diagonal. -/
theorem raw_secondary_singular_cap_preserving_extra_tests
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    (ρ:ℕ→ℝ)(rp:∀i,0<ρ i)(y:ℕ→E3)(belongs:∀i,ρ i • y i∈L)
    {v:E3}(yl:Tendsto y atTop (𝓝 v))(hp:0 < inner ℝ v m)
    (no:∀i:ℕ,¬∃γ:unitInterval→E3,LipschitzWith (i:ℝ≥0) γ ∧ γ 0=y i ∧ γ 1=m ∧ ∀t,ρ i • γ t∈A.leaf m)
    (test:ℕ→ℕ→Prop)(retain:∀i,∀ᶠ j in (l:Filter ℕ),test i j):
    ∃(j φ:ℕ→ℕ)(u:Ultrafilter ℕ)(S₁ L₁:Set E3),
      let b(k:ℕ):=a (j (φ k))/ρ (φ k)
      ∃B:BlowdownRegularAtlas s b u S₁ L₁,Tendsto j atTop atTop ∧ StrictMono φ ∧ (∀i,test i (j i)) ∧ (∃z∈S₁,z≠0) ∧
        Tendsto b atTop (𝓝 0) ∧ (u:Filter ℕ)≤atTop ∧ 0∈S₁ ∧ IsClosed L₁ ∧ IsFlatBlowdownPlane B m 0 ∧ v∈L₁ ∧
        (∃μ:ℝ,0<μ ∧ ∀z∈S₁,μ*‖z‖ ≤ |inner ℝ z m|) ∧
        (∀x∈S₁,∀V∈𝓝 x,∀K:ℝ,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q=>b k • s.position q) p) ∧
        (∀x∉S₁,∃V∈𝓝 x,∃H:ℝ,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q=>b k • s.position q) p≤H) ∧
        (∀x∈L₁,∀V∈𝓝 x,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V) ∧
        (∀x∉L₁,∃V∈𝓝 x,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∉V):=by
  classical
  have leaf:=raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical finer shrinks A iso blowup regular hits outside
    N nc unit orth m axis flat
  obtain ⟨reg,ray,_,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  let X(j:ℕ)(p:s.carrier):=a j • coordinateToEuclidean (s.position p)
  let T₁(i j:ℕ)(p:s.carrier):= (a j/ρ i) • coordinateToEuclidean (s.position p)
  have scale(i j:ℕ)(p:s.carrier):(ρ i)⁻¹ • X j p=T₁ i j p:=by
    change (ρ i)⁻¹ • (a j • coordinateToEuclidean (s.position p))=_
    rw [smul_smul];dsimp [T₁];rw [div_eq_inv_mul]
  choose ε εp excluded using fun i=>normalized_original_paths_eventually_excluded_of_no_leaf_path X l finer L (A.leaf m)
    outside m leaf (ρ i) (rp i) (y i) m (i:ℝ≥0) (e i) (ep i) (no i)
  let r(i:ℕ):=min (ε i) (e i)
  have rpos(i:ℕ):0<r i:=lt_min (εp _) (ep _)
  have hits₁(i:ℕ)(z:E3)(member:ρ i • z∈L):∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,dist (T₁ i j p) z<r i:=by
    filter_upwards [finer (hits _ member (ball (ρ i • z) (ρ i*r i)) (ball_mem_nhds _ (mul_pos (rp i) (rpos i))))] with j near
    obtain ⟨p,hp⟩:=near
    have t:=mem_ball.mp hp
    have eq:ρ i • T₁ i j p=X j p:=by rw [←scale,smul_inv_smul₀ (rp i).ne']
    change dist (X j p) (ρ i • z)<_ at t
    rw [←eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos (rp i)] at t
    exact ⟨p,lt_of_mul_lt_mul_left t (rp i).le⟩
  let good(i j:ℕ):Prop:=(¬∃γ:unitInterval→E3,LipschitzWith (i:ℝ≥0) γ ∧ dist (γ 0) (y i)<ε i ∧
    dist (γ 1) m<ε i ∧ ∀t,γ t∈range (T₁ i j) ∧ e i ≤ inner ℝ (γ t) m) ∧
    (∃p:s.carrier,dist (T₁ i j p) (y i)<r i) ∧ (∃q:s.carrier,dist (T₁ i j q) m<r i)
  have event(i:ℕ):∀ᶠ j in (l:Filter ℕ),good i j:=by
    have axisL:ρ i • m∈L:=(A.leaf_subset_regular reg (ray _ (rp i))).1
    filter_upwards [excluded i,hits₁ i (y i) (belongs _),hits₁ i m axisL] with j neg left right
    refine ⟨?_,left,right⟩
    simpa only [scale] using neg
  obtain ⟨j,φ,u,S₁,L₁,B,jl,mono,chosen,sh,fu,zs,cl,plane,vL,angle,bl,bd,ht,off⟩:=
    raw_isolated_axis_secondary_equator_and_polar_singularities s finer shrinks A iso regular hits outside N unit orth m flat
      ρ rp y belongs yl (fun i j=>good i j ∧ test i j) (fun i=>(event i).and (retain i))
  refine ⟨j,φ,u,S₁,L₁,B,jl,mono,fun i=>(chosen i).2,?_,sh,fu,zs,cl,plane,vL,angle,bl,bd,ht,off⟩
  by_contra! allzero
  have ss:S₁⊆{0}:=fun z hz=>allzero z hz
  have unique:=raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical fu sh B ss bl bd ht off
    N nc unit orth m axis plane
  have vm:v∈B.leaf m:=unique ▸ ⟨vL,hp⟩
  have φl:=mono.tendsto_atTop
  obtain ⟨η,K₀,J,ηp,kp,paths⟩:=raw_original_axis_positive_leaf_uniform_original_paths s horizontal vertical fu sh B
    ss bl bd ht off N nc unit orth m axis plane v vm m (B.mem_leaf_self m)
  have ee:Tendsto (fun k=>e (φ k)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp φl
  have grow:Tendsto (fun k=>(φ k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp φl
  have bound:=grow.eventually (eventually_ge_atTop (J:ℝ))
  have small:=ee.eventually (gt_mem_nhds (lt_min (half_pos ηp) kp))
  have close:=Metric.tendsto_nhds.mp (yl.comp φl) (η/2) (half_pos ηp)
  obtain ⟨k,join,low,big,near⟩:=(paths.and ((small.filter_mono fu).and ((bound.filter_mono fu).and (close.filter_mono fu)))).exists
  obtain ⟨neg,⟨p,pdist⟩,⟨q,qdist⟩⟩:=(chosen (φ k)).1
  have pe:=pdist.trans_le (min_le_right _ _)
  have qe:=qdist.trans_le (min_le_right _ _)
  have ha:=low.trans_le (min_le_left _ _)
  have hb:=low.trans_le (min_le_right _ _)
  have pv:dist (T₁ (φ k) (j (φ k)) p) v<η:=(dist_triangle _ (y (φ k)) _).trans_lt (by
    change dist (T₁ (φ k) (j (φ k)) p) (y (φ k))+dist (y (φ k)) v<η
    change dist (y (φ k)) v<η/2 at near
    linarith)
  obtain ⟨γ,lg,g0,g1,im⟩:=join p q pv (show dist (T₁ (φ k) (j (φ k)) q) m<η from by linarith)
  have lk:J≤(φ k:ℝ≥0):=by exact_mod_cast big
  apply neg
  refine ⟨γ,lg.weaken lk,?_,?_,fun t=>⟨(im t).1,hb.le.trans (im t).2⟩⟩
  · rw [g0];exact pdist.trans_le (min_le_left _ _)
  · rw [g1];exact qdist.trans_le (min_le_left _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_secondary_singular_cap_preserving_extra_tests
