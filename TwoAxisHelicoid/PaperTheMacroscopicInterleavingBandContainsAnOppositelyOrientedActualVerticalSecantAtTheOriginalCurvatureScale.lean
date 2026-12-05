import TwoAxisHelicoid.PaperEveryVerticalChordBetweenConsecutiveTurnsOfATrueAnchoredBlowupGraphContainsMaterialWithTheOtherNormalSign
import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
import TwoAxisHelicoid.ThinSlabPropII13OtherHalfSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A single specified inner chord places the opposite normal inside the
correct polar band and within six curvature lengths of the true core. -/
theorem the_true_inner_turn_gap_contains_a_nearby_physical_point_of_the_other_orientation_on_its_precise_polar_band
    {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ b R:ℝ}{n:ℕ}(lp:0<ℓ)(outer:ℓ<L)(mid:ℓ<R)
    (turns:24≤n)(sp:0≤σ)(small:σ<1)(eps:σ*(2*Real.pi*(n:ℝ)+1)≤1)
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    (ordered:∀w∈almostFlatLogRegion (ℓ/4) L G.α n,w+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) L G.α n → G.u (w+logarithmicGraphStep)<G.u w) :
    let X:=coordinateToEuclidean ∘ s.position
    let v:=fun p:s.carrier=>G.T (surfaceCartesianEquiv (N (X p))) 2
    let w:ℂ:=(Real.log ℓ:ℂ)+((G.α+Real.pi:ℝ):ℂ)*I
    ∃ p:s.carrier,dist (a • X p) (a • X q)<6*ℓ ∧ v (G.Ψ w)*v p≤0 ∧
      G.T (a • s.position p-a • s.position q)∈
        otherHalfBandSpace ((3/4:ℝ)*ℓ) R (G.α+Real.pi/2) (G.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)
          (fun x=>G.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)) := by
  intro X v w
  let φ:=G.α+Real.pi
  let j:=w+logarithmicGraphStep
  have n₁: (23:ℝ)≤((n-1:ℕ):ℝ):=by exact_mod_cast (show 23≤n-1 by omega)
  have n₂: (24:ℝ)≤(n:ℝ):=by exact_mod_cast turns
  have ww : w.re=Real.log ℓ:=by simp [w]
  have jw : j.re=Real.log ℓ:=by simp [j,w,logarithmicGraphStep]
  have wj : j=(Real.log ℓ:ℂ)+((φ+2*Real.pi:ℝ):ℂ)*I:=by dsimp [j,w,φ,logarithmicGraphStep];push_cast;ring
  have inside(k:ℂ)(re:k.re=Real.log ℓ)(im:G.α<k.im ∧ k.im<G.α+2*Real.pi*(n:ℝ)): k∈almostFlatLogRegion (ℓ/4) L G.α n:=
    ⟨re ▸ Real.log_lt_log (by positivity) (by linarith),re ▸ Real.log_lt_log lp outer,im⟩
  have hw:=inside w ww (by simp only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add];constructor <;> nlinarith only [Real.pi_pos,n₂])
  have hj:=inside j jw (by rw [wj];simp only [φ,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add];constructor <;>nlinarith only [Real.pi_pos,n₂])
  have order := ordered w hw hj
  obtain ⟨t,ht,p,middle,sign⟩:=every_consecutive_turn_gap_of_any_anchored_true_blowup_graph_contains_original_material_with_nonpositive_relative_vertical_normal normal ap sp small G hw hj
  change X p=X (G.Ψ w)+t • (X (G.Ψ j)-X (G.Ψ w)) at middle
  have radius(k:ℂ)(hk:k∈almostFlatLogRegion (ℓ/4) L G.α n)(re:k.re=Real.log ℓ) :
      a • X (G.Ψ k)∈ball (a • X q) (6*ℓ) := by
    have htBound:=G.height_le_of_inner_anchor (fun p=>by rw [map_smul]) lp outer sp hk re.ge
    rw [re,Real.exp_log lp] at htBound
    have bound:|G.u k|≤4*ℓ:=by nlinarith only [htBound,mul_le_mul_of_nonneg_right eps lp.le]
    have H:=norm_coord_sq (logarithmicGraph G.u k)
    change ‖coordinateToEuclidean (logarithmicGraph G.u k)‖^2=(exp k).re^2+(exp k).im^2+(G.u k)^2 at H
    have hr:‖exp k‖=ℓ:=by rw [Complex.norm_exp,re,Real.exp_log lp]
    have hsq : (exp k).re^2+(exp k).im^2=ℓ^2 :=by rw [←hr,Complex.sq_norm,Complex.normSq_apply];ring
    have heightSq:(G.u k)^2≤(4*ℓ)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) bound 2
    have strict:‖coordinateToEuclidean (logarithmicGraph G.u k)‖<6*ℓ := by nlinarith only [H,hsq,heightSq,norm_nonneg (coordinateToEuclidean (logarithmicGraph G.u k)),lp,sq_pos_of_pos lp]
    rw [←G.graph.graph k hk,orthogonal_coord_norm_eq G.graph.orthogonal,map_sub,map_smul,map_smul] at strict
    apply mem_ball.mpr
    rw [dist_eq_norm]
    exact strict
  have convexCombination : a • X p=(1-t) • (a • X (G.Ψ w))+t • (a • X (G.Ψ j)):=by rw [middle];module
  refine ⟨p,mem_ball.mp (convexCombination.symm ▸ (convex_ball (a • X q) (6*ℓ)) (radius w hw ww) (radius j hj jw) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)),sign,?_⟩
  let Z:=fun p:s.carrier=>G.T (a • s.position p-a • s.position q)
  let F:E3→L[ℝ](Fin 3→ℝ):=G.T.toContinuousLinearMap.comp (a • surfaceCartesianEquiv.toContinuousLinearMap)
  have val(r:s.carrier): Z r=F (X r)-F (X q):=by dsimp [Z,F,X,Function.comp_apply];rw [map_sub];rfl
  have between:Z p=Z (G.Ψ w)+t • (Z (G.Ψ j)-Z (G.Ψ w)):=by
    rw [val,val,val,middle,map_add,map_smul,map_sub];module
  have first:Z (G.Ψ w)=logarithmicGraph G.u w:=G.graph.graph w hw
  have last:Z (G.Ψ j)=logarithmicGraph G.u j:=G.graph.graph j hj
  rw [first,last] at between
  let z:=G.u w+t*(G.u j-G.u w)
  have ew:exp w=(ℓ:ℂ)*exp ((φ:ℂ)*I):=by change exp ((Real.log ℓ:ℂ)+(φ:ℂ)*I)=_;rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log lp]
  have ej:exp j=exp w:=logarithmicGraph_horizontal_period w
  refine ⟨(ℓ,φ,z),⟨⟨by linarith,mid⟩,⟨by dsimp [φ];linarith only [Real.pi_pos],by dsimp [φ];nlinarith only [n₁,Real.pi_pos]⟩,?_,?_⟩,?_⟩
  · change G.u ((Real.log ℓ:ℂ)+((φ+2*Real.pi:ℝ):ℂ)*I)<z
    rw [←wj];dsimp [z];nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr order)]
  · change z<G.u w
    dsimp [z];nlinarith only [mul_pos ht.1 (sub_pos.mpr order)]
  · change otherHalfBandMap (ℓ,φ,z)=Z p
    rw [between]
    ext i;fin_cases i <;> simp [otherHalfBandMap,logarithmicGraph,ej,ew,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,z]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_inner_turn_gap_contains_a_nearby_physical_point_of_the_other_orientation_on_its_precise_polar_band

