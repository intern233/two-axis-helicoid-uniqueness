import TwoAxisHelicoid.PaperEquatorialProjectedGraphDisks
import TwoAxisHelicoid.PaperRawPlanePositiveHeightSlope
import TwoAxisHelicoid.PaperExponentialProjectionDisk
import TwoAxisHelicoid.PaperQuadraticLowGraphSections
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace


/-- Arbitrarily large logarithmic disks on every sufficiently low single sheet over a flat limiting plane. -/
theorem raw_equatorial_single_leaf_covers_large_log_disks
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (iso:S⊆{0})
    (m:E3)(flat:IsFlatBlowdownPlane A m 0)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {x:E3}(reg:x∈L\S)(single:∀y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    (P:E3→L[ℝ]ℂ)(normP:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)(side:∀v∈A.leaf x,0 < inner ℝ v m) :
    ∀R:ℝ,∀hr:0<R,∃C η:ℝ,1≤C ∧ 0<η ∧ ∀y∈A.leaf x,inner ℝ y m<η*‖P y‖ →
      ∃F:C(closedBall (0:ℂ) R,E3),F ⟨0,mem_closedBall_self hr.le⟩=y ∧
        ∀z,F z∈A.leaf x ∧ P (F z)=Complex.exp z*P y ∧
          0 < inner ℝ (F z) m ∧ inner ℝ (F z) m≤C*inner ℝ y m:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeaf_hausdorff reg
  have emb:=A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth single
  obtain ⟨K,Kp,slope⟩:=raw_flat_plane_positive_leaf_log_height_slope s A finer shrinks regular hits outside iso m flat
  obtain ⟨ρ,δ,rp,dp,sections⟩:=raw_equatorial_uniform_low_graph_sections s A finer shrinks regular hits outside iso m flat
  let M:=IntrinsicBlowdownLeaf A x
  let X:M→E3:=IntrinsicBlowdownLeaf.position
  let T:=innerSL ℝ m
  have action(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have pos(v:M):0<T (X v):=by rw [action];exact side _ v.mem_leaf
  have neq(v:M):X v≠0:=by intro eq;have a:=pos v;rw [eq,map_zero] at a;exact lt_irrefl _ a
  have leafeq(v:M):A.leaf (X v)=A.leaf x:=(A.leaf_eq_or_disjoint _ _).resolve_right
    (fun bad=>Set.disjoint_left.mp bad (A.mem_leaf_self (X v)) v.mem_leaf)
  let U:={v:M|T (X v)<K⁻¹*‖X v‖}
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) U:=by
    apply A.intrinsic_transverse_projection_locally_homeomorphic reg P
    intro q hq v hv zero
    have small:K*T (X q)<‖X q‖:=by
      change T (X q)<K⁻¹*‖X q‖ at hq
      simpa only [←mul_assoc,mul_inv_cancel₀ Kp.ne',one_mul] using mul_lt_mul_of_pos_left hq Kp
    have sb:=slope (X q) (A.leaf_subset_regular reg q.mem_leaf) (neq q)
      (leafeq q ▸ side) v hv
    have bd:=split (coordinateToEuclidean v)
    rw [zero,norm_zero,zero_add] at bd
    rw [action] at small
    by_contra bad
    have nz:coordinateToEuclidean v≠0:=by
      intro eq
      apply bad
      have u:=congrArg surfaceCartesianEquiv eq
      simpa only [surfaceCartesian_toEuclidean,map_zero] using u
    have lt:=mul_lt_mul_of_pos_right small (norm_pos_iff.mpr nz)
    have gt:=mul_le_mul_of_nonneg_left bd (norm_nonneg (X q))
    linarith
  have get(v:M)(low:T (X v)<δ*‖X v‖):
      ∃f:ball (P (X v)) (ρ*‖X v‖)→M,Continuous f ∧
        (∀z:ball (P (X v)) (ρ*‖X v‖),(z:ℂ)=P (X v)→f z=v) ∧
        ∀z:ball (P (X v)) (ρ*‖X v‖),P (X (f z))=z ∧ T (X (f z))≤8*T (X v):=by
    obtain ⟨f,cf,at0,gr⟩:=sections (X v) (A.leaf_subset_regular reg v.mem_leaf) (neq v)
      P T action (by simpa only [action] using split)
      (fun z hz=>action z ▸ side z ((leafeq v) ▸ hz)) low
    let g(z:ball (P (X v)) (ρ*‖X v‖)):M:=⟨f z,(leafeq v) ▸ (gr z).1⟩
    exact ⟨g,emb.continuous_iff.mpr cf,fun z hz=>IntrinsicBlowdownLeaf.ext (at0 z hz),fun z=>(gr z).2⟩
  intro R hr
  obtain ⟨C,η,c1,ep,cover⟩:=low_sheets_cover_arbitrary_logarithmic_disks (M:=M) rp dp (inv_pos.mpr Kp) R hr
  refine ⟨C,η,c1,ep,?_⟩
  intro y yl low
  let v:M:=⟨y,yl⟩
  have pn:P y≠0:=by intro zero;rw [zero,norm_zero,mul_zero] at low;exact lt_asymm low (side y yl)
  obtain ⟨F,F0,image⟩:=cover (fun q:M=>P (X q)) (T ∘ X) (fun q:M=>‖X q‖)
    (T.continuous.comp emb.continuous) emb.continuous.norm pos (fun q=>normP (X q)) loc get v pn
    (show T (X v)<η*‖P (X v)‖ from action (X v) ▸ low)
  refine ⟨⟨X ∘ F,emb.continuous.comp F.continuous⟩,congrArg X F0,fun z=>⟨(F z).mem_leaf,(image z).1,side _ (F z).mem_leaf,?_⟩⟩
  change inner ℝ (X (F z)) m≤C*inner ℝ (X v) m
  simpa only [Function.comp_apply,action] using (image z).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_equatorial_single_leaf_covers_large_log_disks
