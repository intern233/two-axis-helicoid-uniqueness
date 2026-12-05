import TwoAxisHelicoid.PaperTheTangentsNearEveryActualNonzeroSingularityOfTheSameUnmarkedBlowdownObeyAUniformLinearHeightEstimateOnItsEquatorialCone
import TwoAxisHelicoid.PaperConicalNormalResidual
import TwoAxisHelicoid.PaperParallelRegularBlowdownPlaquesControlAllMaterialNormalLinesOnEveryCompactSubsetOfTheirRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem all_original_material_has_arbitrarily_small_normal_tilt_and_scale_invariant_curvature_on_equatorial_wedges_about_each_actual_nonzero_blowdown_singularity
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∀ε>0,∃η>0,∀{n o:E3},o∈S → o≠0 → IsFlatBlowdownPlane A n (inner ℝ o n) →
      ∀D:Set E3,IsCompact D → (∀x∈D,x≠o ∧ dist x o<‖o‖/4 ∧ |inner ℝ (x-o) n|≤η*dist x o) →
        ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀x∈D,∀p:s.carrier,dist (X i p) x<δ →
          ‖n-unorientedNormalProj (N (coordinateToEuclidean (s.position p))) n‖<ε ∧
          dist (X i p) o*surfaceCurvatureScale (fun q=>a i • s.position q) p≤96:=by
  intro X ε ep
  obtain ⟨γ,gp,curv⟩:=every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal s finer sh A blow regular hits outside
  obtain ⟨τ,K,tp,kp,tilt⟩:=on_equatorial_cones_at_every_nonzero_singularity_the_same_unmarked_blowdown_controls_tangent_tilt_by_relative_distance_to_each_flat_height s finer sh A blow regular hits outside
  let η:=min (min γ τ) (ε/K)/2
  have ηp:0<η:=half_pos (lt_min (lt_min gp tp) (div_pos ep kp))
  have hmin:=half_lt_self (lt_min (lt_min gp tp) (div_pos ep kp))
  have ηγ:η<γ:=hmin.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ητ:η<τ:=hmin.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ηε:K*η<ε:=by rw [mul_comm];exact (lt_div_iff₀ kp).mp (hmin.trans_le (min_le_right _ _))
  refine ⟨η,ηp,?_⟩
  intro n o so onz flat D compact inside
  let prop:=fun (i:ℕ)(q:s.carrier)=>‖n-unorientedNormalProj (N (coordinateToEuclidean (s.position q))) n‖<ε ∧
    dist (X i q) o*surfaceCurvatureScale (fun v=>a i • s.position v) q≤96
  let _ : Nonempty s.carrier:=s.topologicalType.surjective.nonempty
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have seq(x:E3)(xd:x∈D)(p:ℕ→s.carrier)(lim:Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 x)):
      ∀ᶠ i in (l:Filter ℕ),prop i (p i):=by
    obtain ⟨ne,near,narrow⟩:=inside x xd
    have dp:=dist_pos.mpr ne
    have xl:x∈L:=by
      by_contra miss
      obtain ⟨U,nb,ev⟩:=outside x miss
      obtain ⟨i,here,absent⟩:=((show ∀ᶠ i in (l:Filter ℕ),X i (p i)∈U from lim nb).and (ev.filter_mono finer)).exists
      exact absent (p i) here
    obtain ⟨xs,ctl⟩:=curv so onz flat x ne near (narrow.trans_lt (mul_lt_mul_of_pos_right ηγ dp))
    obtain ⟨_,bound⟩:=tilt so onz flat x xl ne near (narrow.trans_lt (mul_lt_mul_of_pos_right ητ dp))
    have reg:x∈L\S:=⟨xl,xs⟩
    have rem:‖n-A.normalProjection x n‖≤K*η:=A.normal_residual_of_all_tangents reg n (mul_nonneg kp.le ηp.le) (by
      intro u hu
      have val:=bound (inner ℝ o n) flat u hu
      rw [←inner_sub_left] at val
      apply (mul_le_mul_iff_right₀ dp).mp
      calc
        dist x o*|inner ℝ (coordinateToEuclidean u) n|≤_:=val
        _≤K*(η*dist x o)*‖coordinateToEuclidean u‖:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left narrow kp.le) (norm_nonneg _)
        _=dist x o*(K*η*‖coordinateToEuclidean u‖):=by ring)
    let m:=euclideanUnitChartNormal (A.patches x reg).position 0
    have pm:A.normalProjection x=unorientedNormalProj m:=by simp only [BlowdownRegularAtlas.normalProjection,reg,↓reduceDIte,m]
    rw [pm] at rem
    obtain ⟨σ,sg,nlim⟩:=regular_seq_unit_normal_tendsto unit orth A finer regular hits outside reg lim
    have nn:Tendsto (fun i=>N (coordinateToEuclidean (s.position (p i)))) (l:Filter ℕ) (𝓝 (σ • m)):=nlim
    have proj:unorientedNormalProj (σ • m)=unorientedNormalProj m:=by rcases sg with h|h <;> simp [h,unorientedNormalProj_neg]
    have cont:Continuous (fun v:E3=>‖n-unorientedNormalProj v n‖):=by simp only [unorientedNormalProj_apply];fun_prop
    have rlim:=cont.continuousAt.tendsto.comp nn
    have tiltGood:∀ᶠ i in (l:Filter ℕ),‖n-unorientedNormalProj (N (coordinateToEuclidean (s.position (p i)))) n‖<ε:=
      rlim.eventually_lt_const (by change ‖n-unorientedNormalProj (σ • m) n‖<ε;rw [proj];exact rem.trans_lt ηε)
    have clo:=lim.eventually (ball_mem_nhds x (mul_pos gp dp))
    have also:=lim.eventually (ball_mem_nhds x dp)
    filter_upwards [ctl,clo,also,tiltGood] with i bound nearX small inorm
    refine ⟨inorm,?_⟩
    have bound':=bound (p i) nearX
    have dx:dist (X i (p i)) o≤2*dist x o:=by
      have t:=dist_triangle (X i (p i)) x o
      have d':dist (X i (p i)) x<dist x o:=small
      linarith
    have kn:=surfaceCurvatureScale_nonnegative (fun v=>a i • s.position v) (p i)
    nlinarith only [mul_le_mul_of_nonneg_right dx kn,bound']
  obtain ⟨δ,δp,event⟩:=uniform_neighborhood_of_converging_seeds l finer X prop compact seq
  exact ⟨δ,δp,event⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_has_arbitrarily_small_normal_tilt_and_scale_invariant_curvature_on_equatorial_wedges_about_each_actual_nonzero_blowdown_singularity
