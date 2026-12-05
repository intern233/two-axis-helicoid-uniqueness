import TwoAxisHelicoid.PaperAnyTransverseMaterialOneTurnOnAGenuinelyUniformTrueEuclideanCircleHasOriginalPhysicalSpeedAndTotalVariationAtMostEightPiTimesItsRadius
import TwoAxisHelicoid.PaperEveryRankedBufferedActualOriginalSpiralProducesAGenuineThinMaterialLiftOfExactlyOneUniformlyParametrizedTrueRoundCircleWithFullPositiveReturnRankBound
import TwoAxisHelicoid.PaperAtEverySmallerPrescribedMacroscopicRadiusTheSameUniformRankBoundForAnActualOrderedFlatLevelSpiralPersistsAlongTheWholeOriginalTurnAndItsProportionalTrueTransverseBuffer
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem every_sufficiently_small_genuine_euclidean_circle_at_a_specified_nonzero_flat_level_singularity_has_an_exact_uniformly_parametrized_material_turn_of_length_at_most_eight_pi_r_and_positive_full_return_rank_bounded_independently_of_the_radius
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
:
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    ∃η rMax M:ℝ,0<η ∧ η≤1/64 ∧ 0<rMax ∧ 0<M ∧ ∀r∈Ioc (0:ℝ) rMax,∀ᶠ i in (l:Filter ℕ),
      ∃(U:ℂ→ₗᵢ[ℝ]ℂ)(dir:Bool)(φ:ℝ)(κ:C(unitInterval,s.carrier)),(∀t:unitInterval,
          P (X i (κ t))=P z+U (circleMap 0 r (φ+2*Real.pi*(if dir then t else unitInterval.symm t).val)) ∧
          |inner ℝ (X i (κ t)) m-c|≤4*(η*r) ∧ ∀v:s.carrier,dist (X i v) (X i (κ t))≤5*(η*r) →
          1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) ∧
        (∀u t:unitInterval,dist (X i (κ u)) (X i (κ t))≤(8*Real.pi*r)*dist u t) ∧
        eVariationOn (fun t=>X i (κ t)) univ≤ENNReal.ofReal (8*Real.pi*r) ∧
        inner ℝ (X i (κ 0)) m < inner ℝ (X i (κ 1)) m ∧
        let E:={h:ℝ|h∈Ioo (inner ℝ (X i (κ 0)) m) (inner ℝ (X i (κ 1)) m) ∧ π (X i (κ 0))+h • m∈range (X i)}
        E.Finite ∧ (Nat.card E:ℝ)≤M:=by
  intro X P π
  obtain ⟨η,slope,R,C,D,C₃,rMax,M,ep,es,_,_,_,_,_,maxPos,maxWidth,mp,all⟩:=at_every_sufficiently_small_prescribed_positive_radius_near_any_actual_nonzero_singularity_one_uniform_full_fiber_rank_bound_and_proportional_true_transverse_buffers_hold_on_the_complete_original_turn s normal finer shr A sing regular hits miss nz zs level flat (n:=24) (by decide)
  refine ⟨η,rMax,M,ep,es,maxPos,mp,?_⟩
  intro r rr
  have rp:=rr.1
  let d:=η*r/128
  have dp:0<d:=by dsimp [d];positivity
  obtain ⟨h,hp,choose⟩:=all r rr d dp 0
  have picked:=finer (sing z zs (ball z (min h d)) (ball_mem_nhds _ (lt_min hp dp)) 0)
  filter_upwards [choose,picked] with i material ⟨seed,near,_⟩
  have seedZ:dist (X i seed) z < min h d:=mem_ball.mp near
  obtain ⟨q,path,_,kp,thin,w,frame,buffer,rank⟩:=material seed (mem_ball.mpr (seedZ.trans_le (min_le_left _ _)))
  obtain ⟨j,jm,rank'⟩:=rank
  have core:dist (X i q) z≤η*r/32:=by
    have gap:=path.dist_le
    change dist (X i q) (X i seed)≤η*r/128 at gap
    change dist (X i seed) z < min h (η*r/128) at seedZ
    linarith only [dist_triangle (X i q) (X i seed) z,gap,seedZ.trans_le (min_le_right _ _),mul_pos ep rp]
  have pc:dist (P (X i q)) (P z)≤η*r/32:=by
    rw [dist_eq_norm,←P.map_sub]
    exact ((concentrationPlaneProjection_properties flat.1).2.2.1 _).trans ((dist_eq_norm (X i q) z) ▸ core)
  let φ:=w.graph.α+Real.pi
  have middle:φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((24-1:ℕ):ℝ)-Real.pi/2):=by
    constructor <;> dsimp [φ] <;> norm_num <;> linarith only [Real.pi_pos]
  obtain ⟨fi,card⟩:=rank' φ middle
  have first:w.graph.α<φ:=by dsimp [φ];linarith only [Real.pi_pos]
  have last:φ+2*Real.pi<w.graph.α+2*Real.pi*(24:ℕ):=by dsimp [φ];linarith only [Real.pi_pos]
  obtain ⟨U,dir,κ,body,above,finite,number⟩:=each_ranked_original_spiral_turn_lifts_a_true_uniformly_angular_euclidean_circle_with_positive_bounded_full_material_monodromy_and_a_transverse_tube_at_every_parameter s normal (A.positive i) flat.1 w rp thin (rr.2.trans_lt maxWidth) ep es frame first last (P z) pc
    (fun u hu re=>⟨(buffer u hu re).1,fun v near'=>( (buffer u hu re).2 v near').1⟩) fi
  have shift(θ:ℝ):Complex.exp ((Real.log r:ℂ)+(θ:ℂ)*Complex.I)=circleMap 0 r θ:=by
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log rp]
    simp [circleMap]
  have circle(t:unitInterval):P (X i (κ t))=P z+U (circleMap 0 r (φ+2*Real.pi*(if dir then t else unitInterval.symm t).val)):=by
    have eq: P (X i (κ t))=P z+U (Complex.exp ((Real.log r:ℂ)+((φ+2*Real.pi*(if dir then t else unitInterval.symm t).val:ℝ):ℂ)*Complex.I)):=(body t).1
    rwa [shift] at eq
  have offset:|inner ℝ (X i q) m-c|≤η*r/32:=by
    rw [←level,←inner_sub_left]
    have h:=abs_real_inner_le_norm (X i q-z) m
    rw [flat.1,mul_one,←dist_eq_norm] at h
    exact h.trans core
  have bound(t:unitInterval):|inner ℝ (X i (κ t)) m-c|≤4*(η*r):=by
    have h:|inner ℝ (X i (κ t)-X i q) m|≤3*(η*r):=(body t).2.1
    rw [inner_sub_left] at h
    have tri:=abs_add_le (inner ℝ (X i (κ t)) m-inner ℝ (X i q) m) (inner ℝ (X i q) m-c)
    rw [sub_add_sub_cancel] at tri
    linarith only [h,tri,offset,mul_pos ep rp]
  obtain ⟨speed,length⟩:=a_transverse_actual_once_uniformly_traversed_true_euclidean_circle_has_physical_speed_and_variation_bounded_by_eight_pi_times_its_radius s normal (A.positive i) flat.1 (P z) rp U dir φ κ circle
    (fun t=>(body t).2.2 _ (by rw [dist_self];positivity))
  refine ⟨U,dir,φ,κ,fun t=>⟨circle t,bound t,(body t).2.2⟩,speed,length,above,finite,?_⟩
  exact (Nat.cast_le.mpr (number.trans_eq card)).trans jm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_small_genuine_euclidean_circle_at_a_specified_nonzero_flat_level_singularity_has_an_exact_uniformly_parametrized_material_turn_of_length_at_most_eight_pi_r_and_positive_full_return_rank_bounded_independently_of_the_radius
