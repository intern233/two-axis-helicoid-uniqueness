import TwoAxisHelicoid.PaperEveryInfiniteDistinctFiberOfAFarBoundedHeightLeafAccumulatesAtATrueParallelFlatLevel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Both ends of the infinitely turning fiber of an actual bounded nonflat
leaf locate the two genuine boundary planes of the whole connected gap.
The two spatial limit points project to the prescribed exterior seed. -/
theorem the_two_ends_of_the_actual_exterior_logarithmic_sheet_locate_both_genuine_boundary_planes_of_its_full_flat_height_gap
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
      ∀G:C({z:ℂ|0≤z.re},E3),G ⟨0,by simp⟩=y →
      (∀z,G z∈A.leaf y) → (∀z,P (G z)=Complex.exp z.val*P y) →
      ∃u∈closure (range G),∃v∈closure (range G),P u=P y ∧ P v=P y ∧
        IsFlatBlowdownPlane A n (inner ℝ u n) ∧ IsFlatBlowdownPlane A n (inner ℝ v n) ∧
        (∀z∈A.leaf y,inner ℝ u n< inner ℝ z n ∧ inner ℝ z n< inner ℝ v n) ∧
        ∀c∈Ioo (inner ℝ u n) (inner ℝ v n),¬IsFlatBlowdownPlane A n c := by
  obtain ⟨R,rp,order⟩:=every_bounded_leaf_at_a_nonflat_height_of_an_actual_original_blowdown_has_only_strict_full_turn_order_on_its_exterior_logarithmic_sheets
    s finer sh A blow regular hits outside N nc unit orth flat P pn split hp
  obtain ⟨T,_,cluster⟩:=an_infinite_sequence_of_distinct_returns_over_one_far_projected_point_of_an_actual_bounded_leaf_accumulates_on_a_genuine_flat_plane
    s finer sh A blow regular hits outside N nc unit orth flat P pn split hp
  refine ⟨max R T,rp.trans_le (le_max_left _ _),?_⟩
  intro y yr far gap bound G g0 gr proj
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s finer sh A blow regular hits outside N nc unit orth flat yr gap
  let h:=fun z:E3=>inner ℝ z n
  have hc:Continuous h:=continuous_id.inner continuous_const
  let τ:ℂ:=2*(Real.pi:ℂ)*Complex.I
  have tre:τ.re=0:=by dsimp [τ];rw [Complex.mul_I_re];norm_num
  let Z(k:ℤ):{z:ℂ|0≤z.re}:=⟨(k:ℂ)*τ,by change 0≤((k:ℂ)*τ).re;rw [Complex.mul_re,tre];simp⟩
  have next(k:ℤ):Z (k+1)=exteriorLogarithmicPositiveTurn (Z k):=Subtype.ext (by change ((↑(k+1:ℤ):ℂ)*τ)=(k:ℂ)*τ+τ;push_cast;ring)
  have pZ(k:ℤ):P (G (Z k))=P y:=by
    rw [proj]
    have e:Complex.exp (Z k).val=Complex.exp 0:=Complex.exp_eq_exp_iff_exists_int.mpr ⟨k,by change (k:ℂ)*τ=0+(k:ℂ)*τ;rw [zero_add]⟩
    rw [e,Complex.exp_zero,one_mul]
  have zero:Z 0=⟨0,by simp⟩:=Subtype.ext (by simp [Z])
  obtain ⟨f,base,sheet,projF,mono⟩:∃f:ℤ→E3,f 0=y ∧ (∀k,f k∈range G) ∧ (∀k,P (f k)=P y) ∧ StrictMono (h ∘ f):=by
    rcases order y yr ((le_max_left _ _).trans_lt far) gap bound G gr proj with up|down
    · refine ⟨fun k=>G (Z k),(congrArg G zero).trans g0,fun k=>mem_range_self _,pZ,strictMono_int_of_lt_succ ?_⟩
      intro k;change inner ℝ (G (Z k)) n< inner ℝ (G (Z (k+1))) n;rw [next];exact up _
    · have anti:StrictAnti (fun k:ℤ=>h (G (Z k))):=strictAnti_int_of_succ_lt (fun k=>by rw [next];exact down _)
      refine ⟨fun k=>G (Z (-k)),by change G (Z (-0))=y;rw [neg_zero,zero,g0],fun k=>mem_range_self _,fun k=>pZ _,fun _ _ hw=>anti (neg_lt_neg hw)⟩
  have inLeaf:range G⊆A.leaf y:=by rintro _ ⟨z,rfl⟩;exact gr _
  have fi:Injective f:=fun _ _ eq=>mono.injective (congrArg h eq)
  let up(k:ℕ):=f ((k:ℤ)+1)
  let down(k:ℕ):=f (-((k:ℤ)+1))
  have farT: T<‖P y‖:=(le_max_right _ _).trans_lt far
  obtain ⟨v,_,pv,_,vf,k,_,cv⟩:=cluster y yr farT bound single up (fun j=>inLeaf (sheet _)) (fun j=>projF _) (fun i j eq=>by have a:=fi eq;omega)
  obtain ⟨u,_,pu,_,uf,l',_,cu⟩:=cluster y yr farT bound single down (fun j=>inLeaf (sheet _)) (fun j=>projF _) (fun i j eq=>by have a:=fi eq;omega)
  have uc:u∈closure (range G):=mem_closure_of_tendsto cu (Eventually.of_forall fun i=>sheet _)
  have vc:v∈closure (range G):=mem_closure_of_tendsto cv (Eventually.of_forall fun i=>sheet _)
  have low:h u<h y:=by
    have le:h u≤h (f (-1)):=le_of_tendsto (hc.continuousAt.tendsto.comp cu) (Eventually.of_forall fun i=>mono.monotone (show -(((l' i:ℕ):ℤ)+1)≤(-1:ℤ) from by omega))
    rw [←base];exact le.trans_lt (mono (show (-1:ℤ)<0 by norm_num))
  have high:h y<h v:=by
    have le:h (f 1)≤h v:=ge_of_tendsto (hc.continuousAt.tendsto.comp cv) (Eventually.of_forall fun i=>mono.monotone (show (1:ℤ)≤(((k i:ℕ):ℤ)+1) from by omega))
    rw [←base];exact (mono (show (0:ℤ)<1 by norm_num)).trans_le le
  have side(c:ℝ)(fc:IsFlatBlowdownPlane A n c): (∀z∈A.leaf y,c<h z) ∨ (∀z∈A.leaf y,h z<c):=
    a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fc yr (fun e=>gap (e ▸ fc))
  have lo:∀z∈A.leaf y,h u<h z:=(side _ uf).resolve_right fun bad=>low.not_ge (bad y (A.mem_leaf_self _)).le
  have hi:∀z∈A.leaf y,h z<h v:=(side _ vf).resolve_left fun bad=>high.not_ge (bad y (A.mem_leaf_self _)).le
  refine ⟨u,uc,v,vc,pu,pv,uf,vf,fun z hz=>⟨lo z hz,hi z hz⟩,?_⟩
  intro c between fc
  rcases side _ fc with above|below
  · have closed:=closure_minimal (fun x (gx:x∈range G)=>(above _ (inLeaf gx)).le) (show IsClosed {z:E3|c≤h z} from isClosed_le continuous_const hc) uc
    exact between.1.not_ge closed
  · have closed:=closure_minimal (fun x (gx:x∈range G)=>(below _ (inLeaf gx)).le) (show IsClosed {z:E3|h z≤c} from isClosed_le hc continuous_const) vc
    exact between.2.not_ge closed
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_ends_of_the_actual_exterior_logarithmic_sheet_locate_both_genuine_boundary_planes_of_its_full_flat_height_gap
