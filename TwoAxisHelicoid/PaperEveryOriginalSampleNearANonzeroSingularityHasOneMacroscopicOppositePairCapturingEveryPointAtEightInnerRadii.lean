import TwoAxisHelicoid.PaperEveryNearbyMaterialSampleAtEveryNonzeroRawSingularityReachesOppositelyOrientedMacroscopicSheetsOnTheSameOriginalBlowupPair
import TwoAxisHelicoid.PaperEveryGenuineMaterialSampleProducesACurvatureCoreCapturingAllNearbySheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The very same high curvature core carries the true opposite graph
pair and reaches every sheet in its eight-inner-radius ball. This
uniform capture is available at every sample near the singularity. -/
theorem every_original_sample_at_a_nonzero_true_singularity_has_an_opposite_pair_with_uniform_capture_of_all_eight_inner_radii
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n){η:ℝ}(ηp:0<η) :
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ L C U:ℝ, 0<σ ∧ σ≤η ∧ 102400*σ≤1 ∧ 2*Real.pi*(n:ℝ)*σ≤1/100 ∧ 0<L ∧ 1≤C ∧ 0<U ∧
      ∀ν:E3→E3,IsGeometricUnitNormalField s.image ν → ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) q (C/κ i q) L n σ) ∧
          ∀w:s.carrier,dist (X i w) (X i q)<8*(C/κ i q) → HasShortPhysicalPath (X i) q w (U/κ i q) :=by
  intro X κ
  obtain ⟨σ₀,s₀,pairs⟩:=every_controlled_intrinsic_blowup_core_has_two_genuine_macroscopic_sheets_with_globally_opposite_geometric_orientation
  let E:=2*Real.pi*(n:ℝ)+1
  have Ep:0<E:=by dsimp [E];positivity
  let σ:=min (min σ₀ η) (min (1/102400:ℝ) ((1/100:ℝ)/E))
  have sp:0<σ:=lt_min (lt_min s₀ ηp) (lt_min (by norm_num) (div_pos (by norm_num) Ep))
  have smin:σ≤σ₀:=(min_le_left _ _).trans (min_le_left _ _)
  have sη:σ≤η:=(min_le_left _ _).trans (min_le_right _ _)
  have slim:σ≤1/102400:=(min_le_right _ _).trans (min_le_left _ _)
  have total:= (le_div_iff₀ Ep).mp ((min_le_right (min σ₀ η) (min (1/102400:ℝ) ((1/100:ℝ)/E))).trans (min_le_right _ _))
  have prod:2*Real.pi*(n:ℝ)*σ≤1/100:=by change σ*E≤1/100 at total;dsimp only [E] at total;nlinarith only [total,sp]
  obtain ⟨C,D,C₃,V,J,c1,d8,_,vp,jp,all⟩:=pairs turns sp (by linarith only [slim]) smin prod
  obtain ⟨B,_,gen⟩:=all s
  let T:=max (V+2) (8*C)
  have tp:0<T:=lt_of_lt_of_le (by linarith:0<V+2) (le_max_left _ _)
  obtain ⟨U,up,gather⟩:=every_material_sample_near_a_true_singularity_has_a_core_capturing_all_nearby_sheets s ap shr z nz sing T tp
  let R:=‖z‖/32
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  have dp:0<D:=by linarith only [d8]
  refine ⟨σ,R/(2*D),C,U,sp,sη,by linarith only [slim],prod,by positivity,c1,up,?_⟩
  intro ν normal θ ep H
  let G:=max H ((J+8*D*100*C+V)/R)
  obtain ⟨h,hp,cores⟩:=gather (min θ R) (lt_min ep rp) G
  have lim:∀ᶠ i in atTop,a i*B<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  refine ⟨min h R,lt_min hp rp,?_⟩
  filter_upwards [cores,lim] with i select limit
  intro p pn
  obtain ⟨q,pq,big,pos,cap⟩:=select p (ball_subset_ball (min_le_left _ _) pn)
  have mult: J+8*D*100*C+V<κ i q*R:=(div_lt_iff₀ rp).mp ((le_max_right H _).trans_lt big)
  have pc:0<8*D*100*C:=by have cpos:=zero_lt_one.trans_le c1;positivity
  have j:J/κ i q<R:=(div_lt_iff₀ pos).mpr (by linarith only [mult,pc,vp,mul_comm (κ i q) R])
  have v:V/κ i q<R:=(div_lt_iff₀ pos).mpr (by linarith only [mult,pc,jp,mul_comm (κ i q) R])
  have fits:8*D*100*(C/κ i q)<R:=by
    rw [←mul_div_assoc,div_lt_iff₀ pos]
    linarith only [mult,jp,vp,mul_comm (κ i q) R]
  have near:dist (X i p) z<R:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have close:dist (X i q) z<2*R:=by linarith only [dist_triangle (X i q) (X i p) z,pq.dist_le,near,min_le_right θ R]
  have lower:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have far:a i*B+5*R+J/κ i q≤‖X i q‖:=by dsimp only [R] at *;linarith only [lower,limit,j,close,norm_nonneg z]
  have ctrl(w:s.carrier)(path:HasShortPhysicalPath (X i) q w ((V+1)/κ i q)):κ i w≤2*κ i q:=
    (cap w (path.dist_le.trans_lt (div_lt_div_of_pos_right (lt_of_lt_of_le (by linarith:V+1<V+2) (le_max_left _ _)) pos))).2
  obtain ⟨P,_⟩:=gen ν normal (a i) (ap i) R rp q far pos fits v ctrl
  refine ⟨q,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt big,pos,⟨P⟩,?_⟩
  intro w nearQ
  have h':dist (X i w) (X i q)<(8*C)/κ i q:=by simpa only [mul_div_assoc] using nearQ
  exact (cap w (h'.trans_le (div_le_div_of_nonneg_right (le_max_right _ _) pos.le))).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_sample_at_a_nonzero_true_singularity_has_an_opposite_pair_with_uniform_capture_of_all_eight_inner_radii
