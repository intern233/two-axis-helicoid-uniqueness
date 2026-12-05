import TwoAxisHelicoid.PaperTrueOriginalAreaConcentrationAtOnePointOfAMovingRegularSecondaryLeafProvidesTwoDistinctStrictlyOrderedArbitrarilySmallActualOriginalNormalGraphsOnEveryCompactlyContainedCoveringDisk
import TwoAxisHelicoid.PaperRawFullPathOriginalSheets
import TwoAxisHelicoid.PaperPhysicalOrderedPathLifts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval
/-- The exact original fibers contain two different arbitrarily low marks
along one filter. A uniform bound on the total sheet count is allowed. -/
def TwoLowMaterialFiberSeeds {ι M:Type*}(l:Filter ι)(Z:ι→M→E3)(x v:E3):Prop:=
  ∀e>0,∀ᶠ i in l,∃u w:ℝ,u<w ∧ |u|<e ∧ |w|<e ∧ x+u • v∈range (Z i) ∧ x+w • v∈range (Z i)
/-- The two genuine sheets can be continued in their strict order along
any prescribed compact path. In particular double fibers propagate even
when the actual area stays bounded. -/
theorem RegularCenteredMaterialTrack.two_genuine_low_material_fiber_seeds_propagate_to_the_endpoint_of_every_parameter_path
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(op:IsOpen Ω)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let V:=euclideanUnitChartNormal F
    ∀γ:C(unitInterval,ℂ),(∀t,γ t∈Ω) →
      TwoLowMaterialFiberSeeds (l:Filter ℕ) Z (X (γ 0)) (V (γ 0)) →
      TwoLowMaterialFiberSeeds (l:Filter ℕ) Z (X (γ 1)) (V (γ 1)) := by
  intro Z X V γ within double ε ep
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have sx:ContDiffOn ℝ ∞ X Ω:=fun w hw=>(coordinateToEuclidean.contDiff.contDiffAt.comp w (geom w hw).1).contDiffWithinAt
  have sv:ContDiffOn ℝ ∞ V Ω:=fun w hw=>(smooth_actual_chart_unit_normal (geom w hw).1 (geom w hw).2).contDiffWithinAt
  obtain ⟨r,rp,angles⟩:=track.original_tangent_planes_approach_the_parameter_tangent_planes_uniformly_on_every_compact_parameter_set finer bp normal (isCompact_range γ.continuous) (Set.range_subset_iff.mpr within) geom (1/16) (by norm_num)
  let h:=min r ε
  have hp:0<h:=lt_min rp ep
  let hit:=fun (i:ℕ) (t:unitInterval) (a:ℝ)=>X (γ t)+a • V (γ t)∈range (Z i)
  have extend:∀e>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀a:ℝ,|a|<d → hit i 0 a →
      ∃g:C(unitInterval,ℝ),g 0=a ∧ ∀t,|g t|<e ∧ hit i t (g t):=by
    apply compact_path_height_continuation hit
    intro t
    obtain ⟨U,ou,mem,_,win⟩:=track.every_low_original_seed_extends_to_an_exact_normal_section_over_each_compact_subset_of_one_uniform_local_parameter_window finer bp normal op geom (γ t) (within t)
    refine ⟨γ ⁻¹' U,ou.preimage γ.continuous,mem,?_⟩
    intro K compact sub e ee
    obtain ⟨d,dp,ev⟩:=win (γ '' K) (compact.image γ.continuous) (image_subset_iff.mpr sub) e ee
    refine ⟨d,dp,ev.mono ?_⟩
    intro i hi v inside a small ha
    obtain ⟨p,eq⟩:=ha
    obtain ⟨g,f,cg,_,g0,_,data⟩:=hi (γ v) (mem_image_of_mem γ inside) p a small eq
    exact ⟨g ∘ γ,cg.comp γ.continuous.continuousOn (fun _ hw=>mem_image_of_mem γ hw),g0,
      fun w hw=>⟨(data _ (mem_image_of_mem γ hw)).1,⟨f _,(data _ (mem_image_of_mem γ hw)).2⟩⟩⟩
  obtain ⟨d,dp,ext⟩:=extend h hp
  filter_upwards [double d dp,ext,angles] with i ⟨a,c,ord,aa,ac,sa,sc⟩ row ang
  obtain ⟨f,fa,lf⟩:=row a aa sa
  obtain ⟨g,gc,lg⟩:=row c ac sc
  have lift (u:C(unitInterval,ℝ))(law:∀t,|u t|<h ∧ hit i t (u t))(t:unitInterval):∃p:s.carrier,
      X (γ t)+u t • V (γ t)=Z i p ∧ inner ℝ (V (γ t)) (N p)≠0:=by
    obtain ⟨p,eq⟩:=(law t).2
    have near:dist (Z i p) (X (γ t))=|u t|:=by rw [eq,dist_eq_norm,show X (γ t)+u t • V (γ t)-X (γ t)=u t • V (γ t) by abel,norm_smul,Real.norm_eq_abs,euclideanUnitChartNormal_unit (geom _ (within t)).2,mul_one]
    have clos:=ang (γ t) (mem_range_self t) p (near ▸ (law t).1.trans_le (min_le_left _ _))
    have bound:1/2≤|inner ℝ (V (γ t)) (N p)|:=(plaque_directed_normal_bounds (unit p) clos (by rw [sub_self,norm_zero];norm_num)).1
    exact ⟨p,eq.symm,fun zero=>by rw [zero,abs_zero] at bound;norm_num at bound⟩
  have emb:IsClosedEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i))
  have keep:=physical_normal_tracks_agree_or_keep_order op X V (Z i) N emb sx sv nc (fun p=>centered_original_dilation_has_a_genuine_smooth_immersed_chart_with_the_original_material_normal orth (q i) p (bp i)) γ.continuous within f.continuous g.continuous (lift f lf) (lift g lg) 0
  exact ⟨f 1,g 1,keep.2 (by simpa only [fa,gc] using ord) 1,(lf 1).1.trans_le (min_le_right _ _),(lg 1).1.trans_le (min_le_right _ _),(lf 1).2,(lg 1).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.two_genuine_low_material_fiber_seeds_propagate_to_the_endpoint_of_every_parameter_path
