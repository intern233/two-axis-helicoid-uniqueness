import TwoAxisHelicoid.PaperLowLeafUniformPlanarSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
private theorem lower_planar_chords_force_injective_center_differential {F:ℂ→ℂ}{r k:ℝ}
    (rp:0<r)(kp:0<k)(smooth:DifferentiableAt ℝ F 0)
    (low:∀u∈closedBall (0:ℂ) r,∀v∈closedBall (0:ℂ) r,k*dist u v≤dist (F u) (F v)):Injective (fderiv ℝ F 0) := by
  have small(v:ℂ):k*‖v‖≤‖fderiv ℝ F 0 v‖:=by
    have limit:=((smooth.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right).norm
    apply le_of_tendsto_of_tendsto (f:=fun _:ℝ=>k*‖v‖) tendsto_const_nhds limit
    have inside:(fun t:ℝ=>(0:ℂ)+t • v) ⁻¹' ball 0 r∈𝓝[>] 0:=by
      apply nhdsWithin_le_nhds
      have cont:Continuous (fun t:ℝ=>(0:ℂ)+t • v):=continuous_const.add (continuous_id.smul continuous_const)
      exact cont.continuousAt.preimage_mem_nhds (by simpa only [zero_smul,add_zero] using isOpen_ball.mem_nhds (mem_ball_self rp))
    filter_upwards [inside,self_mem_nhdsWithin] with t near pos
    have tp:0<t:=pos
    have chord:=low (0+t • v) (ball_subset_closedBall near) 0 (mem_closedBall_self rp.le)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp,dist_eq_norm] at chord
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp),←div_eq_inv_mul]
    apply (le_div_iff₀ tp).mpr
    linarith only [show k*‖v‖*t=k*(t*‖v‖) by ring,chord]
  intro v w eq
  have estimate:=small (v-w)
  rw [map_sub,eq,sub_self,norm_zero] at estimate
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right estimate kp) (norm_nonneg _)))

/-- Near a regular point, every sufficiently low sheet of a one-sided
leaf contains a continuous graph over a planar disk of fixed radius,
starting at its given center and staying within eight times its height.
All three scales are independent of the leaf and the starting height. -/
theorem BlowdownRegularAtlas.low_affine_one_sided_leaf_uniform_transverse_planar_sections
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (ns:x∉S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ η ρ δ:ℝ,0<η ∧ 0<ρ ∧ 0<δ ∧ ∀ y∈L \ S,dist y x<η →
      ∀ (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (b₀:ℝ), (∀ q:E3,‖q‖≤‖P q‖+|T q|) →
      (∀ q∈A.leaf y,0<T q-b₀) → T y-b₀<δ →
      (∀v∈A.tangentPlane y,P (coordinateToEuclidean v)=0 → v=0) ∧
      ∃ f:ball (P y) ρ→E3,Continuous f ∧
        (∀ b:ball (P y) ρ,(b:ℂ)=P y → f b=y) ∧
        ∀ b:ball (P y) ρ,f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)-b₀≤8*(T y-b₀) := by
  obtain ⟨η,d,c,_,ep,dp,domain,cp,_,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns regular hits outside
  let r:=d/4
  let k:=c/2
  let δ:=c*d/128
  have rp:0<r:=by dsimp [r];positivity
  have kp:0<k:=half_pos cp
  have δp:0<δ:=by dsimp [δ];positivity
  refine ⟨η,k*r,δ,ep,mul_pos kp rp,δp,?_⟩
  intro y reg near P T b₀ split pos low
  obtain ⟨Q,_,contained,chord,_⟩:=disks y reg.1 near
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  let H:=fun z=>T (Y z)-b₀
  have center:Y 0=y:=Q.center
  have f0:F 0=P y:=congrArg P center
  have h0:H 0=T y-b₀:=congrArg (fun q=>T q-b₀) center
  have sub:closedBall (0:ℂ) r⊆closedBall 0 d:=closedBall_subset_closedBall (by dsimp [r];linarith)
  have inside:closedBall (0:ℂ) r⊆ball 0 (1/4096):=sub.trans (closedBall_subset_ball domain)
  have cf(z:ℂ)(hz:z∈closedBall 0 r):ContDiffAt ℝ 1 F z:=
    P.contDiff.contDiffAt.comp z (coordinateToEuclidean.contDiff.contDiffAt.comp z (Q.analytic z (inside hz)).contDiffAt)
  have harmonic:HarmonicOnNhd H (ball 0 d):=fun z hz=>
    (((Q.harmonic z (ball_subset_ball domain.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T).sub (harmonicAt_const b₀)
  obtain ⟨height,hslope⟩:=positive_harmonic_disk_quarter_height_chords dp harmonic
    (fun z hz=>pos _ (contained z (ball_subset_closedBall hz)))
  have tiny:64*H 0/d≤k:=by
    rw [h0]
    apply (div_le_iff₀ dp).mpr
    dsimp [k,δ] at *
    linarith
  have lower(u:ℂ)(hu:u∈closedBall 0 r)(v:ℂ)(hv:v∈closedBall 0 r):k*dist u v≤dist (F u) (F v):=by
    have ch:c*dist u v≤dist (Y u) (Y v):=(chord u (sub hu) v (sub hv)).1
    have parts:dist (Y u) (Y v)≤dist (F u) (F v)+|H u-H v|:=by
      simpa only [dist_eq_norm,map_sub,F,H,comp_apply,sub_sub_sub_cancel_right] using split (Y u-Y v)
    have dh:|H u-H v|≤k*dist u v:=(hslope v hv u hu).trans (mul_le_mul_of_nonneg_right tiny dist_nonneg)
    dsimp [k] at dh ⊢
    nlinarith only [ch,parts,dh]
  constructor
  · intro v tv kill
    have zz:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
    rw [←A.tangentPlane_eq_of_patch reg Q zz Q.center] at tv
    obtain ⟨w,rfl⟩:=tv
    have inj:=lower_planar_chords_force_injective_center_differential rp kp ((cf 0 (mem_closedBall_self rp.le)).differentiableAt one_ne_zero) lower
    have dy:=coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 zz).differentiableAt.hasFDerivAt
    have df:HasFDerivAt F _ 0:=P.hasFDerivAt.comp 0 dy
    have eq:fderiv ℝ F 0 w=0:=by rw [df.fderiv];exact kill
    have wz:w=0:=inj (eq.trans (map_zero _).symm)
    rw [wz,map_zero]
  obtain ⟨J,cj,jprop,jlower⟩:=planar_chart_inverse_from_lower_chords rp kp
    (fun z hz=>(cf z hz).continuousAt.continuousWithinAt) (fun z hz=>cf z (ball_subset_closedBall hz)) lower
  have res:∃ f:ball (F 0) (k*r)→E3,Continuous f ∧
        (∀ b:ball (F 0) (k*r),(b:ℂ)=F 0 → f b=y) ∧
        ∀ b:ball (F 0) (k*r),f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)-b₀≤8*(T y-b₀) := by
    have cy:ContinuousOn Y (ball 0 r):=coordinateToEuclidean.continuous.comp_continuousOn
      (Q.analytic.continuousOn.mono (ball_subset_closedBall.trans inside))
    refine ⟨Y ∘ J,cy.comp_continuous cj (fun b=>(jprop b).1),?_,?_⟩
    · intro b at0
      have eq:F (J b)=F 0 := (jprop b).2.trans at0
      have dl:=lower (J b) (ball_subset_closedBall (jprop b).1) 0 (mem_closedBall_self rp.le)
      rw [eq,dist_self] at dl
      have same:J b=0:=dist_le_zero.mp (nonpos_of_mul_nonpos_right dl kp)
      change Y (J b)=y
      rwa [same]
    · intro b
      have hb:=ball_subset_closedBall (jprop b).1
      refine ⟨contained _ (sub hb),(jprop b).2,?_⟩
      change H (J b)≤8*(T y-b₀)
      rw [←h0]
      exact height (J b) hb
  rwa [f0] at res
/-- Low sheets have a common positive graph radius and a common height
threshold near an arbitrary nonempty compact set avoiding the singular locus. -/
theorem BlowdownRegularAtlas.compact_low_affine_one_sided_leaf_uniform_transverse_planar_sections
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {K:Set E3} (kc:IsCompact K) (kn:K.Nonempty) (ks:Disjoint K S)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ U:Set E3,IsOpen U ∧ K⊆U ∧ ∃ ρ δ:ℝ,0<ρ ∧ 0<δ ∧ ∀ y∈(L \ S)∩U,
      ∀ (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (b₀:ℝ), (∀ q:E3,‖q‖≤‖P q‖+|T q|) →
      (∀ q∈A.leaf y,0<T q-b₀) → T y-b₀<δ →
      (∀v∈A.tangentPlane y,P (coordinateToEuclidean v)=0 → v=0) ∧
      ∃ f:ball (P y) ρ→E3,Continuous f ∧
        (∀ b:ball (P y) ρ,(b:ℂ)=P y → f b=y) ∧
        ∀ b:ball (P y) ρ,f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)-b₀≤8*(T y-b₀) := by
  classical
  have ns(x:K):(x:E3)∉S:=Set.disjoint_left.mp ks x.property
  choose r ρ δ rp ρp δp estimates using fun x:K=>
    A.low_affine_one_sided_leaf_uniform_transverse_planar_sections finer (ns x) (regular x (ns x)) hits outside
  let O (x:K):=ball (x:E3) (r x)
  obtain ⟨I,cover⟩:=kc.elim_finite_subcover O (fun _=>isOpen_ball) (fun x hx=>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp ⟨x,hx⟩)⟩)
  obtain ⟨x,xi,_⟩:=mem_iUnion₂.mp (cover kn.choose_spec)
  obtain ⟨i,_,rhoMin⟩:=I.exists_min_image ρ ⟨x,xi⟩
  obtain ⟨j,_,deltaMin⟩:=I.exists_min_image δ ⟨x,xi⟩
  refine ⟨⋃ k∈I,O k,isOpen_biUnion (fun _ _=>isOpen_ball),cover,ρ i,δ j,ρp i,δp j,?_⟩
  intro y hy P T b₀ split pos low
  obtain ⟨k,ki,close⟩:=mem_iUnion₂.mp hy.2
  obtain ⟨kernel,F,cf,base,graph⟩:=estimates k y hy.1 close P T b₀ split pos (low.trans_le (deltaMin k ki))
  let e:ball (P y) (ρ i)→ball (P y) (ρ k):=Set.inclusion (ball_subset_ball (rhoMin k ki))
  exact ⟨kernel,F ∘ e,cf.comp (continuous_inclusion _),(fun b eq=>base (e b) eq),(fun b=>graph (e b))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.low_affine_one_sided_leaf_uniform_transverse_planar_sections
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_low_affine_one_sided_leaf_uniform_transverse_planar_sections
