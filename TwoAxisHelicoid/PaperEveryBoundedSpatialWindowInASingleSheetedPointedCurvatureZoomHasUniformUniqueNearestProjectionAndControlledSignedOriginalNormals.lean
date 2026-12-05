import TwoAxisHelicoid.PaperUniformStrongLocalMaterialChordArcAtCurvatureScaleForcesAnEntireSingleActualTangentGraphAroundEveryMaterialPointInEachBoundedWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Uniform full tangent-graph coverage yields unique global nearest material points in a
uniform neighborhood and a uniform chord estimate for the signed original normal field. -/
theorem the_whole_curvature_normalized_original_surface_has_uniform_reach_and_normal_chord_control_on_each_uniformly_single_sheeted_window
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i){l:Filter ℕ}(N:s.carrier→E3)(unit:∀q,‖N q‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (v:s.carrier)=>b i • X v
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    (∀T>0,∃ρ>0,∀ᶠ i in l,∀p:s.carrier,‖Z i p‖<T →
      ∃G:UniformTangentGraph (fun w=>b i • s.position w) N p 2 (1/32),
      ∀v:s.carrier,dist (W i v) (W i p)<ρ →
        ∃z∈ball (0:ℂ) (1/32),G.complexParameter (unit p) z=v ∧ ‖z‖≤dist (W i v) (W i p)) →
    ∀T>0,∃τ>0,∀ᶠ i in l,
      (∀x:E3,‖x‖<T → (∃w:s.carrier,dist x (Z i w)<τ) →
        ∃!p:s.carrier,∀v:s.carrier,dist x (Z i p)≤dist x (Z i v)) ∧
      ∀p v:s.carrier,‖Z i p‖<T → dist (Z i v) (Z i p)<τ →
        ‖N v-N p‖≤8*dist (Z i v) (Z i p):=by
  intro X W Z graphs T tp
  obtain ⟨ρ,rp,get⟩:=graphs (T+1) (by positivity)
  let τ:=min (ρ/4) (1/64)
  have pos:0<τ:=lt_min (by positivity) (by norm_num)
  have small:τ≤ρ/4:=min_le_left _ _
  have bound:τ≤1/64:=min_le_right _ _
  have eq(i:ℕ)(w:s.carrier):Z i w=W i w-W i (q i):=smul_sub _ _ _
  have chord(i:ℕ)(v w:s.carrier):dist (Z i v) (Z i w)=dist (W i v) (W i w):=by rw [eq,eq,dist_sub_right]
  refine ⟨τ,pos,?_⟩
  filter_upwards [get] with i sheet
  constructor
  · intro x hx ⟨w,near⟩
    let Y:=fun v:s.carrier=>b i • s.position v
    let y:=x+W i (q i)
    have trans(v:s.carrier):dist y (coordinateToEuclidean (Y v))=dist x (Z i v):=by
      change dist (x+W i (q i)) (coordinateToEuclidean (b i • s.position v))=_
      rw [map_smul,eq]
      change dist (x+W i (q i)) (W i v)=dist x (W i v-W i (q i))
      simpa only [sub_add_cancel] using (dist_add_right x (W i v-W i (q i)) (W i (q i)))
    have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (b i) (bp i).ne').isClosedEmbedding.comp s.closedEmbedding
    obtain ⟨p,_,nearest⟩:=tube_exists_nearest emb ⟨w⟩ y
    have mp(v:s.carrier):dist x (Z i p)≤dist x (Z i v):=by rw [←trans,←trans];exact nearest v
    refine ⟨p,mp,?_⟩
    intro v mv
    have nearP:dist x (Z i p)<τ:=(mp w).trans_lt near
    have nearV:dist x (Z i v)<τ:=(mv w).trans_lt near
    have inside:‖Z i p‖<T+1:=by
      have tri:=dist_triangle (Z i p) x 0
      rw [dist_zero_right,dist_zero_right,dist_comm (Z i p) x] at tri
      linarith only [tri,hx,nearP,bound]
    obtain ⟨G,full⟩:=sheet p inside
    have dvp:dist (W i v) (W i p)<ρ:=by
      rw [←chord]
      have tri:=dist_triangle (Z i v) x (Z i p)
      rw [dist_comm (Z i v) x] at tri
      linarith only [nearP,nearV,tri,small,rp]
    obtain ⟨z,hz,hv,_⟩:=full v dvp
    have co:G.complexPosition (unit p) 0=coordinateToEuclidean (Y p):=G.complexPosition_zero _
    have cv:G.complexPosition (unit p) z=coordinateToEuclidean (Y v):=congrArg (coordinateToEuclidean ∘ Y) hv
    have one:(0:ℂ)=z:=by
      apply actual_tangent_graph_nearest_point_unique G (unit p) (by norm_num) (mem_ball_self (by norm_num)) hz (y:=y)
      · apply Eventually.of_forall
        intro k
        rw [co]
        exact nearest _
      · rw [co,cv,trans,trans]
        exact le_antisymm (mp v) (mv p)
      · rw [co,trans]
        linarith only [nearP,bound]
    rw [←one,G.complexParameter_zero] at hv
    exact hv.symm
  · intro p v hp near
    obtain ⟨G,full⟩:=sheet p (hp.trans (by linarith))
    rw [chord] at near ⊢
    obtain ⟨z,hz,h,zn⟩:=full v (near.trans_le (by linarith))
    have normal:=G.normal_change (normalReferencePlaneCoordinates (unit p) z) ((normalReferencePlaneCoordinates_ball (unit p)).mpr hz)
    change ‖N (G.complexParameter (unit p) z)-N p‖≤4*2*‖normalReferencePlaneCoordinates (unit p) z‖ at normal
    rw [h,LinearIsometryEquiv.norm_map] at normal
    linarith only [normal,zn]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_curvature_normalized_original_surface_has_uniform_reach_and_normal_chord_control_on_each_uniformly_single_sheeted_window
