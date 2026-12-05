import TwoAxisHelicoid.PaperAWholeOpenPortionOfAnUnmarkedBlowdownConfinedToAnAffinePlaneIsRegularAwayFromTheOriginAndHasThatPlaneNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem shrinking_height_oscillation_on_an_open_set_forces_constant_limiting_height
    {P:Type*}(Y:ℕ→P→E3){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {L U:Set E3}(op:IsOpen U)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:P,Y i p∈V)
    {v:ℕ→E3}{n:E3}(axes:Tendsto v (l:Filter ℕ) (𝓝 n))
    {e:ℕ→ℝ}(small:Tendsto e (l:Filter ℕ) (𝓝 0))
    (slab:∀i,∀p q,Y i p∈U → Y i q∈U → |inner ℝ (Y i p-Y i q) (v i)|≤e i):
    ∀x∈L,x∈U → ∀y∈L,y∈U → inner ℝ x n=inner ℝ y n:=by
  intro x xl xu y yl yu
  obtain ⟨p,cp⟩:=local_set_hits_have_full_converging_selection Y (hits x xl)
  obtain ⟨q,cq⟩:=local_set_hits_have_full_converging_selection Y (hits y yl)
  have hp:=cp.mono_left finer
  have hq:=cq.mono_left finer
  have bound:∀ᶠ i in (l:Filter ℕ),|inner ℝ (Y i (p i)-Y i (q i)) (v i)|≤e i:=by
    filter_upwards [hp.eventually (op.mem_nhds xu),hq.eventually (op.mem_nhds yu)] with i pi qi
    exact slab i (p i) (q i) pi qi
  have zero:=le_of_tendsto_of_tendsto ((hp.sub hq).inner (𝕜:=ℝ) axes).abs small bound
  exact sub_eq_zero.mp (by simpa only [←inner_sub_left] using abs_nonpos_iff.mp zero)

/-- A cofinal sequence of physical annuli has strictly positive normalized
width in every direction. The two witnesses can depend on the direction.
The height difference also controls projection onto any translated plane. -/
theorem every_original_has_a_shrinking_scale_sequence_with_uniformly_positive_width_against_all_moving_affine_planes
    (s:PaperSurface):
    let U:Set E3:={y|Real.exp (-1)/2<‖y‖ ∧ ‖y‖<Real.exp 1+1}
    let X:=coordinateToEuclidean ∘ s.position
    ∃(a:ℕ→ℝ)(ε:ℝ),(∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧ 0<ε ∧
      ∀ᶠ i in atTop,∀v:E3,‖v‖=1 → ∃p q:s.carrier,
        a i • X p∈U ∧ a i • X q∈U ∧ ε< |inner ℝ (a i • (X p-X q)) v|:=by
  classical
  intro U X
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨a,ap,sh,tilt⟩:=some_original_scale_sequence_forces_a_nonzero_singularity_or_a_uniformly_different_regular_normal_for_every_axis s normal
  refine ⟨a,?_⟩
  by_contra no
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i):0<e i:=by dsimp [e];positivity
  have shr:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let thin(i k:ℕ):=∃v:E3,‖v‖=1 ∧ ∀p q:s.carrier,a k • X p∈U → a k • X q∈U →
    |inner ℝ (a k • (X p-X q)) v|≤e i
  have late(i g:ℕ):∃k,g≤k ∧ thin i k:=by
    by_contra! good
    apply no
    refine ⟨e i,ap,sh,ep i,eventually_atTop.mpr ⟨g,?_⟩⟩
    intro k hg v vu
    by_contra! none
    exact good k hg ⟨v,vu,fun p q hp hq=>none p q hp hq⟩
  let f:ℕ→ℕ:=Nat.rec (late 0 0).choose (fun i prev=>(late (i+1) (prev+1)).choose)
  have inc:StrictMono f:=strictMono_nat_of_lt_succ fun i=>(late (i+1) (f i+1)).choose_spec.1
  have row(i):thin i (f i):=by cases i with
    | zero=>exact (late 0 0).choose_spec.2
    | succ i=>exact (late (i+1) (f i+1)).choose_spec.2
  choose v unit slabs using row
  obtain ⟨g,S,L,l,incg,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s (a ∘ f) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  let Y(i:ℕ)(p:s.carrier):=a (f (g i)) • X p
  have bounded:∀ᶠ i in (l:Filter ℕ),(v ∘ g) i∈sphere (0:E3) 1:=.of_forall fun i=>mem_sphere_zero_iff_norm.mpr (unit _)
  obtain ⟨n,sphereN,cv⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map (v ∘ g)) bounded
  have cn:Tendsto (v ∘ g) (l:Filter ℕ) (𝓝 n):=cv
  have un:‖n‖=1:=mem_sphere_zero_iff_norm.mp sphereN
  have openU:IsOpen U:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have constant:=shrinking_height_oscillation_on_an_open_set_forces_constant_limiting_height Y finer openU hits cn ((shr.comp incg.tendsto_atTop).mono_left finer)
    (fun i p q hp hq=>by simpa only [Y,comp_apply,←smul_sub] using slabs (g i) p q hp hq)
  obtain ⟨x,xl,lo,hi,alt⟩:=tilt (f ∘ g) (inc.comp incg) finer A reg hits outside n un
  have xu:x∈U:=⟨(half_lt_self (Real.exp_pos (-1))).trans_le lo,lt_of_le_of_lt hi (by linarith)⟩
  have nz:x≠0:=norm_pos_iff.mp ((Real.exp_pos _).trans_le lo)
  obtain ⟨hx,sign⟩:=local_affine_planarity_of_actual_support_at_a_nonzero_point_excludes_singularity_and_fixes_its_normal s ((sh.comp inc.tendsto_atTop).comp incg.tendsto_atTop) A blow outside xl nz un (openU.mem_nhds xu)
    (fun y yl yu=>constant y yl yu x xl xu)
  rcases alt with sx|⟨_,angle⟩
  · exact hx.2 sx
  let b:=euclideanUnitChartNormal (A.patches x hx).position 0
  change n=b ∨ n= -b at sign
  change 1/8≤dist b n ∧ 1/8≤dist b (-n) at angle
  rcases sign with h|h
  · have err:=angle.1;rw [h,dist_self] at err;norm_num at err
  · have err:=angle.2;rw [h,neg_neg,dist_self] at err;norm_num at err

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_has_a_shrinking_scale_sequence_with_uniformly_positive_width_against_all_moving_affine_planes
