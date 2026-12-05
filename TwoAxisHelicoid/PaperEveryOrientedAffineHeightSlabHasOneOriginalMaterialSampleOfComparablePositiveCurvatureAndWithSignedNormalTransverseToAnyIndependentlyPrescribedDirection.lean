import TwoAxisHelicoid.PaperEveryArbitrarilyFarAndArbitrarilyThinOpenAffineHeightSlabOfThePointedMinimalPlaneContainsNormalsUniformlyTransverseToEveryPrescribedDirection
import TwoAxisHelicoid.PaperEveryOriginalSampleNearAnActualPointedSpatialPointHasUniformlyNearlyTheSameLimitingSignedNormal
import TwoAxisHelicoid.PaperNoOpenSpatialWindowAtAnyPointOfANonflatPointedGeodesicPlaneCanLoseAllCurvatureOfTheOriginalMaterial
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- In any prescribed thin affine slab, one and the same original sample has positive
curvature bounded away from zero and signed normal transverse to the independently chosen
test direction. All three quantitative bounds are uniform over both unit directions. -/
theorem CenteredOriginalPlaneCharts.uniform_simultaneous_original_curvature_and_signed_gauss_transversality_in_every_prescribed_affine_height_slab
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(proper:IsProperMap F)(base:F 0=0)
    (side:∀n:E3,‖n‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0 < inner ℝ (F u) n)
    (limit:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ))
    {ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)
    (dense:∀m:E3,‖m‖=1→∀ε>0,∃x∈range F,dist (ν x) m<ε)(N:s.carrier→E3):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    (∀x∈range F,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
      Tendsto (N ∘ w) (l:Filter ℕ) (𝓝 (ν x))) →
    (∀T>0,∃ρ>0,∀ᶠ i in (l:Filter ℕ),∀p v:s.carrier,‖Z i p‖<T → dist (Z i v) (Z i p)<ρ →
      ‖N v-N p‖≤8*dist (Z i v) (Z i p)) →
    ∀H:ℝ,∀ε>0,∃K:ℕ,∀ᶠ i in (l:Filter ℕ),∀n:E3,‖n‖=1→∀m:E3,‖m‖=1→∃v:s.carrier,
      ‖Z i v‖<(K:ℝ) ∧ |inner ℝ (Z i v) n-H|<ε ∧ 1<((K:ℝ)+1)*|inner ℝ (N v) m| ∧
      1<((K:ℝ)+1)*surfaceCurvatureScale (fun p=>b i • s.position p) v:=by
  classical
  intro X Z desc lips H ε ep
  obtain ⟨_,_,η,ap,fnd⟩:=A.uniform_signed_gauss_transversality_in_every_prescribed_open_affine_height_slab proper base side field dense H (half_pos ep)
  let S:=(sphere (0:E3) 1) ×ˢ (sphere (0:E3) 1)
  choose u _ ht hi using fun t:S=>fnd t.val.1 (mem_sphere_zero_iff_norm.mp t.property.1) t.val.2 (mem_sphere_zero_iff_norm.mp t.property.2)
  let V:=fun t:S=>{p:E3×E3| |inner ℝ (F (u t)) p.1-H|<ε/2 ∧ η < |inner ℝ (ν (F (u t))) p.2|}
  have vo(t:S):IsOpen (V t):=by
    change IsOpen ({p:E3×E3| |inner ℝ (F (u t)) p.1-H|<ε/2} ∩ {p:E3×E3|η < |inner ℝ (ν (F (u t))) p.2|})
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
  have cov:S⊆⋃t:S,V t:=by intro x hx;exact mem_iUnion.mpr ⟨⟨x,hx⟩,ht _,hi _⟩
  obtain ⟨P,all⟩:=((isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:E3) 1)).elim_finite_subcover V vo cov
  have windows(t:S):∃d>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F (u t))<d → dist (N v) (ν (F (u t)))<η/2:=by
    let w:=fun i=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • u t)
    have atU:Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 (F (u t))):=limit.tendstoLocallyUniformlyOn.tendsto_at (s:=univ) (mem_univ (u t))
    exact uniform_signed_normal_control_near_one_actual_spatial_limit_from_one_marked_material_sample Z N lips w atU (desc _ (mem_range_self _) w atU) (half_pos ap)
  choose d dp normal using windows
  let r:=fun t:S=>min (d t) (ε/2)
  have rp(t:S):0<r t:=lt_min (dp t) (half_pos ep)
  choose c cp curved using fun t:S=>A.actual_positive_curvature_in_every_spatial_window bp proper base side (u t) (rp t)
  choose k large using fun t:S=>exists_nat_gt (max (‖F (u t)‖+ε) (max (2/η) (1/c t)))
  let K:=P.sup k
  refine ⟨K,?_⟩
  filter_upwards [(eventually_all_finset P).mpr (fun t _=>(curved t).and (normal t))] with i good n un m um
  obtain ⟨t,used,near⟩:=mem_iUnion₂.mp (all (show (n,m)∈S from ⟨mem_sphere_zero_iff_norm.mpr un,mem_sphere_zero_iff_norm.mpr um⟩))
  obtain ⟨v,hv,cv⟩:=(good t used).1
  have value(w:s.carrier):coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) w)=Z i w:=by simp only [centeredCurvatureDilation,map_smul,map_sub,Z,X,comp_apply]
  rw [value] at hv
  have tilted:dist (N v) (ν (F (u t)))<η/2:=(good t used).2 v (hv.trans_le (min_le_left _ _))
  have close:dist (Z i v) (F (u t))<ε/2:=hv.trans_le (min_le_right _ _)
  have diff(v w m:E3)(un:‖m‖=1):|inner ℝ v m-inner ℝ w m|≤dist v w:=by
    rw [←inner_sub_left,dist_eq_norm]
    simpa only [un,mul_one] using abs_real_inner_le_norm (v-w) m
  have ht':|inner ℝ (F (u t)) n-H|<ε/2:=near.1
  have hi':η < |inner ℝ (ν (F (u t))) m|:=near.2
  have ga:η/2 < |inner ℝ (N v) m|:=by
    have tr:=abs_sub_le (inner ℝ (ν (F (u t))) m) (inner ℝ (N v) m) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at tr
    linarith only [hi',tr,(diff _ _ m um).trans_lt tilted]
  have tk:(k t:ℝ)≤(K:ℝ):=by exact_mod_cast (show k t≤K from Finset.le_sup used)
  have size:‖F (u t)‖+ε<(K:ℝ):=((le_max_left _ _).trans_lt (large t)).trans_le tk
  have big:max (2/η) (1/c t)<(K:ℝ):=((le_max_right _ _).trans_lt (large t)).trans_le tk
  have gaK:2<(K:ℝ)*η:=(div_lt_iff₀ ap).mp ((le_max_left _ _).trans_lt big)
  have cuK:1<(K:ℝ)*(c t):=(div_lt_iff₀ (cp t)).mp ((le_max_right _ _).trans_lt big)
  have pos:0≤(K:ℝ)+1:=by positivity
  refine ⟨v,?_,(abs_sub_le _ (inner ℝ (F (u t)) n) _).trans_lt (by linarith only [(diff _ _ n un).trans_lt close,ht']),?_,?_⟩
  · have tr:=dist_triangle (Z i v) (F (u t)) 0
    rw [dist_zero_right,dist_zero_right] at tr
    linarith only [tr,close,size,ep]
  · nlinarith only [gaK,mul_le_mul_of_nonneg_left ga.le pos,ap]
  · nlinarith only [cuK,mul_le_mul_of_nonneg_left cv pos,cp t]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.uniform_simultaneous_original_curvature_and_signed_gauss_transversality_in_every_prescribed_affine_height_slab
