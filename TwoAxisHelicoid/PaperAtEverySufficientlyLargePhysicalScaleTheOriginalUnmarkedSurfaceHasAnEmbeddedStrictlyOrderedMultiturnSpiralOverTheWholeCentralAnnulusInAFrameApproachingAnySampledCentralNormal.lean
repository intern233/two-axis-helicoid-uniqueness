import TwoAxisHelicoid.PaperEveryActualUnmarkedBlowdownHasGenuineOriginalMultiturnMaterialSpiralsAtArbitrarilySmallCentralHeightOverEveryCompactPolarRectangleContainingTheUnitCircle
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The actual original material covers the entire specified polar rectangle.
The signed height is relative to the origin, and the material graph and its
intervening sheets lie in the moving central equatorial window. -/
def HasOrderedCentralOriginalSpiral (s:PaperSurface)(N:E3→E3)(a lo hi B ε:ℝ)(v m:E3)(unit:‖m‖=1):Prop:=
  let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
  let D:=Icc lo hi ×ˢ Icc 0 B
  let E:=Icc lo hi ×ˢ Icc 0 (B-1)
  let Y:=fun z:ℝ×ℝ=>concentrationPlaneInclusion unit (z.1 • orientationRay (z.2:OrientationCircle))
  ∃δ>0,∃G:ℝ×ℝ→s.carrier,
    let H:=fun z=>inner ℝ (X (G z)) m
    IsEmbedding (fun z:D=>G z.val) ∧
      (∀z∈D,|H z|< min δ ε ∧ |inner ℝ (X (G z)) v|<ε ∧ inner ℝ m (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ X (G z)=Y z+H z • m) ∧
      ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)) ∧
      ∀z∈D,∀p:s.carrier,dist (X p) (Y z)<δ → surfaceCurvatureScale s.position p<ε*a ∧
        (‖N (coordinateToEuclidean (s.position p))-v‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+v‖<ε)
/-- A single material graph at each sufficiently large spatial scale winds the
prescribed number of turns, with its phase and strict ordering continuous in radius. -/
theorem all_sufficiently_large_spatial_scales_of_one_original_unmarked_surface_have_an_actual_strictly_ordered_spiral_in_its_true_moving_central_equatorial_window
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){u:ℝ→E3}
    (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {lo hi B ε:ℝ}(lp:0<lo)(base:1∈Icc lo hi)(turn:1≤B)(ep:0<ε):
    ∃d>0,∀a∈Ioo (0:ℝ) d,∃m:E3,∃mu:‖m‖=1,‖m-u a‖<ε ∧ HasOrderedCentralOriginalSpiral s N a lo hi B ε (u a) m mu:=by
  by_contra! fail
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i:=by dsimp [e];positivity
  choose a ab impossible using fun i:ℕ=>fail (e i) (ep' i)
  have ap(i:ℕ):0<a i:=(ab i).1
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  have cv:∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1:=.of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  obtain ⟨m,_,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m):=mlim
  have flat:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  let η:=min (ε/4) (1/4)
  have hp:0<η:=lt_min (by positivity) (by norm_num)
  have he:η≤ε/4:=min_le_left _ _
  have h1:η≤1:= (min_le_right _ _).trans (by norm_num)
  let τ:=η/(hi+1)
  have den:1≤hi+1:=by linarith only [base.2]
  have tp:0<τ:=div_pos hp (zero_lt_one.trans_le den)
  have te:τ≤η:=div_le_self hp.le den
  obtain ⟨δ,dp,graphs⟩:=D.every_unmarked_raw_blowdown_has_an_actual_original_embedded_material_spiral_over_each_full_central_annular_rectangle_at_arbitrarily_small_height normal flat lp base turn hp
  obtain ⟨i,⟨G,emb,track,ord,cap⟩,near⟩:=(graphs.and (Metric.tendsto_nhds.mp mc τ tp)).exists
  have close:‖m-v i‖<τ:=by rw [←dist_eq_norm,dist_comm];exact near
  have near':‖m-v i‖<ε:=by linarith only [close,te,he,ep]
  apply impossible (f i) m flat.1 near'
  let X:=fun p:s.carrier=>a (f i) • coordinateToEuclidean (s.position p)
  let J:=concentrationPlaneInclusion flat.1
  let Y:=fun z:ℝ×ℝ=>J (z.1 • orientationRay (z.2:OrientationCircle))
  let H:=fun z=>inner ℝ (X (G z)) m
  refine ⟨δ,dp,G,emb,?_,ord,?_⟩
  · intro z zd
    obtain ⟨thin,ang,eq⟩:=track z zd
    change |H z|< min δ η at thin
    change X (G z)=Y z+H z • m at eq
    have hη:=thin.trans_le (min_le_right _ _)
    have nh:‖Y z‖=z.1:=by
      change ‖J (z.1 • orientationRay _)‖=_
      rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg (lp.trans_le zd.1.1).le,orientationRay_norm,mul_one]
    have normBound:‖X (G z)‖≤hi+1:=by
      rw [eq]
      have tri:=norm_add_le (Y z) (H z • m)
      rw [nh,norm_smul,Real.norm_eq_abs,flat.1,mul_one] at tri
      linarith only [tri,zd.1.2,hη,h1]
    have cmp:=abs_real_inner_le_norm (X (G z)) (m-v i)
    rw [inner_sub_right] at cmp
    have mulBound:=mul_le_mul normBound (le_of_lt close) (norm_nonneg _) (zero_le_one.trans den)
    have prod:(hi+1)*τ=η:=by dsimp [τ];field_simp
    have hh:|inner ℝ (X (G z)) (v i)|≤|H z|+|inner ℝ (X (G z)) m-inner ℝ (X (G z)) (v i)|:=by
      have h:=abs_sub_le (inner ℝ (X (G z)) (v i)) (inner ℝ (X (G z)) m) 0
      simpa only [H,sub_zero,abs_sub_comm (inner ℝ (X (G z)) (v i)) (inner ℝ (X (G z)) m),add_comm] using h
    refine ⟨lt_min (thin.trans_le (min_le_left _ _)) (by linarith only [hη,he,ep]),?_,ang,eq⟩
    change |inner ℝ (X (G z)) (v i)|<ε
    linarith only [hh,cmp,mulBound,prod,he,hη,ep]
  · intro z zd p pNear
    obtain ⟨cur,angles⟩:=cap z zd p pNear
    have cp:η*(a ∘ f) i≤ε*a (f i):=mul_le_mul_of_nonneg_right (by linarith only [he,ep]) (ap _).le
    refine ⟨cur.trans_le cp,?_⟩
    let b:=N (coordinateToEuclidean (s.position p))
    rcases angles with plus|minus
    · left
      have tri:=norm_sub_le_norm_sub_add_norm_sub b m (v i)
      change ‖b-m‖<η at plus
      change ‖b-v i‖<ε
      linarith only [tri,plus,close,te,he,ep]
    · right
      have tri:=norm_sub_le_norm_sub_add_norm_sub b (-m) (-(v i))
      simp only [sub_neg_eq_add,neg_add_eq_sub, norm_sub_rev (v i) m] at tri
      change ‖b+m‖<η at minus
      change ‖b+v i‖<ε
      linarith only [tri,minus,close,te,he,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_sufficiently_large_spatial_scales_of_one_original_unmarked_surface_have_an_actual_strictly_ordered_spiral_in_its_true_moving_central_equatorial_window
