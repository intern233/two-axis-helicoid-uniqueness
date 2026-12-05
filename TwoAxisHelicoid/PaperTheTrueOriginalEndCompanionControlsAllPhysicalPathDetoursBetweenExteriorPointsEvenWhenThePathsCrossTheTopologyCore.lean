import TwoAxisHelicoid.PaperTheWholeOriginalConjugateVectorHasACompactCutoffPreservingItsExactPhysicalEndLaw
import TwoAxisHelicoid.PaperEveryActualShortPhysicalPathControlsItsTrueEndConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal

/-- Clipping the middle interval of scalar values preserves all
larger differences up to twice the clipping radius. -/
private theorem signed_origin_cutoff_is_nonexpanding {C:ℝ}(cp:0≤C):
    let g:=fun u:ℝ=>u-max (-C) (min C u)
    (∀u:ℝ,|g u-u|≤C) ∧ (∀u:ℝ,|u|≤C → g u=0) ∧ ∀u v:ℝ,|g u-g v|≤|u-v|:=by
  intro g
  refine ⟨?_,?_,?_⟩
  · intro u
    dsimp only [g]
    rw [abs_le]
    constructor <;> have lo:=le_max_left (-C) (min C u) <;> have hi:=max_le (show -C≤C by linarith) (min_le_left C u) <;> linarith
  · intro u small
    have b:=abs_le.mp small
    simp only [g,min_eq_right b.2,max_eq_right b.1,sub_self]
  · intro u v
    wlog uv:u≤v generalizing u v
    · rw [abs_sub_comm (g u),abs_sub_comm u]
      exact this v u (le_of_not_ge uv)
    rw [abs_of_nonpos (sub_nonpos.mpr uv),abs_le]
    simp only [g,max_def,min_def]
    split_ifs <;> constructor <;> linarith

/-- A single additive constant, independent of direction, controls
every exterior endpoint pair on the original torus. The material path
may cross any compact part of the surface. -/
theorem every_true_original_end_companion_has_a_uniform_additive_bound_for_all_unrestricted_original_paths_including_those_crossing_the_topology_core
    (s:PaperSurface)
    (K:Set s.carrier)(Y R:s.carrier→Fin 3→ℝ)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (ck:IsCompact K):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    ∃D C:ℝ,0<D ∧ 0≤C ∧ ∀(n:E3),‖n‖=1 → ∀p q:s.carrier,D≤‖X p‖ → D≤‖X q‖ →
      ∀T:ℝ,HasShortPhysicalPath X p q T → |inner ℝ (V q-V p) n|≤T+C:=by
  intro X V
  obtain ⟨J,Z,D,dp,_,_,exactCore,agree,bdd,diff,_⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials s ck Y R companion
  obtain ⟨B,cap⟩:=bdd (D+1)
  let C:=max 0 B
  have cp:0≤C:=le_max_left _ _
  let g:=fun u:ℝ=>u-max (-C) (min C u)
  obtain ⟨err,kill,short⟩:=signed_origin_cutoff_is_nonexpanding cp
  have xc:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  refine ⟨D,2*C,dp,by positivity,?_⟩
  intro n nu p q farp farq T path
  let W:=coordinateToEuclidean ∘ Z
  let f:=fun z=>inner ℝ (W z) n
  have zero(z:s.carrier)(inBall:‖X z‖≤D+1):g (f z)=0:=by
    apply kill
    exact (abs_real_inner_le_norm (W z) n).trans (by rw [nu,mul_one];exact (cap z inBall).trans (le_max_right _ _))
  have localBound(c:ℝ)(one:1<c)(z:s.carrier):∀ᶠ u in 𝓝 z,dist (g (f u)) (g (f z))≤c*dist (X u) (X z):=by
    by_cases inside:‖X z‖<D+1
    · filter_upwards [xc.norm.continuousAt.tendsto.eventually_lt_const inside] with u close
      rw [zero u close.le,zero z inside.le,dist_self];exact mul_nonneg ((zero_lt_one.trans one).le) dist_nonneg
    · have off:z∉J:=by
        rw [exactCore]
        intro member
        have lo:=mem_closedBall_zero_iff.mp member
        change ‖X z‖≤D at lo
        linarith
      have near:=original_end_conjugate_centered_chords s J Z (fun P w free dx=>⟨(diff P w free dx).1,fun v=>((diff P w free dx).2 v).2.le⟩) off one 1
      filter_upwards [near] with u h
      rw [Real.dist_eq]
      apply (short (f u) (f z)).trans
      have innerBound:=abs_real_inner_le_norm (W u-W z) n
      rw [inner_sub_left,nu,mul_one,←dist_eq_norm] at innerBound
      exact innerBound.trans (by simpa only [X,W,Function.comp_apply,one_smul] using h)
  obtain ⟨γ,L,lc,lip⟩:=path
  have almost(c:ℝ)(one:1<c):dist (g (f q)) (g (f p))≤c*(L:ℝ):=by
    have control(t:unitInterval):∀ᶠ u in 𝓝 t,dist (g (f (γ u))) (g (f (γ t)))≤(c*(L:ℝ))*dist u t:=by
      filter_upwards [γ.continuous.continuousAt.tendsto.eventually (localBound c one (γ t))] with u hu
      calc
        _≤c*dist (X (γ u)) (X (γ t)):=hu
        _≤c*((L:ℝ)*dist u t):=mul_le_mul_of_nonneg_left (lip.dist_le_mul u t) ((zero_lt_one.trans one).le)
        _=_:=by ring
    simpa only [Path.target,Path.source] using unit_interval_centered_speed_bounds_control_endpoints (fun u=>g (f (γ u))) control
  have bound:dist (g (f q)) (g (f p))≤(L:ℝ):=by
    by_contra! bad
    let d:=dist (g (f q)) (g (f p))
    let β:=(d-(L:ℝ))/((L:ℝ)+1)
    have pos:0<β:=div_pos (sub_pos.mpr bad) (by positivity)
    have eq:β*((L:ℝ)+1)=d-(L:ℝ):=div_mul_cancel₀ _ (by positivity)
    have z:=almost (1+β) (by linarith)
    change d≤(1+β)*(L:ℝ) at z
    nlinarith only [pos,eq,z]
  rw [Real.dist_eq] at bound
  have identity(z:s.carrier)(far:D≤‖X z‖):f z=inner ℝ (V z) n:=by dsimp only [f,W,V,Function.comp_apply];rw [agree z far]
  rw [inner_sub_left,←identity q farq,←identity p farp]
  have left:=abs_le.mp (err (f p))
  have right:=abs_le.mp (err (f q))
  have mid:=abs_le.mp bound
  exact abs_le.mpr ⟨by linarith only [left.1,right.2,mid.1,lc],by linarith only [left.2,right.1,mid.2,lc]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_original_end_companion_has_a_uniform_additive_bound_for_all_unrestricted_original_paths_including_those_crossing_the_topology_core
