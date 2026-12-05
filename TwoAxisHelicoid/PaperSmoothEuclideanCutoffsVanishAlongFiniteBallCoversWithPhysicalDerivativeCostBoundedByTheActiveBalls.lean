import TwoAxisHelicoid.PaperRadialLogTwoPlaneDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Topology Metric
open scoped Topology ContDiff
private theorem bounded_bump_derivative {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][ProperSpace E][FiniteDimensional ℝ E]
    [HasContDiffBump E] (χ:ContDiffBump (0:E)):
    ∃C>0,∀x,‖fderiv ℝ (χ:E→ℝ) x‖≤C:=by
  have cont:Continuous (fderiv ℝ (χ:E→ℝ)):=(χ.contDiff (n:=1)).continuous_fderiv (by simp)
  have cp:=χ.hasCompactSupport.fderiv (𝕜:=ℝ)
  obtain ⟨b,bp,bd⟩:=(cp.image cont).isBounded.exists_pos_norm_le
  refine ⟨b,bp,fun x=>?_⟩
  by_cases h:x∈tsupport (fderiv ℝ (χ:E→ℝ))
  · exact bd _ (mem_image_of_mem _ h)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero];exact bp.le

/-- One fixed smooth profile suffices for all radii, all centers and all
finite cardinalities. The cutoff vanishes on the covered set and equals one
away from the doubled balls. Its derivative is charged once to each active
tripled ball. -/
theorem there_are_smooth_euclidean_cutoffs_around_arbitrary_finite_ball_covers_with_uniform_first_derivative_cost
    :∃C>0,∀(n:ℕ)(c:Fin n→E3){d:ℝ},0<d→
      ∃F:E3→ℝ,ContDiff ℝ ∞ F ∧ (∀y,0≤F y) ∧
        (∀y,(∃i,dist y (c i)<d)→F=ᶠ[𝓝 y] 0) ∧
        (∀y,(∀i,2*d≤dist y (c i))→F y=1) ∧
        ∀y v,|fderiv ℝ F y v|≤(C/d)*(∑i:Fin n,(ball (c i) (3*d)).indicator (fun _:E3=>(1:ℝ)) y)*‖v‖:=by
  classical
  let χ:ContDiffBump (0:E3):=⟨1,2,by norm_num,by norm_num⟩
  let ζ:ContDiffBump (0:ℝ):=⟨1/4,1/2,by norm_num,by norm_num⟩
  obtain ⟨b,bp,db⟩:=bounded_bump_derivative χ
  obtain ⟨k,kp,dk⟩:=bounded_bump_derivative ζ
  refine ⟨k*b,mul_pos kp bp,?_⟩
  intro n c d dp
  let T(i:Fin n)(y:E3):=d⁻¹ • (y-c i)
  let U(i:Fin n):=fun y=>χ (T i y)
  let S:=fun y=>∑i:Fin n,U i y
  let F: E3→ℝ:=fun y=>ζ (S y)
  have st(i:Fin n):ContDiff ℝ ∞ (T i):=by dsimp [T];fun_prop
  have su(i:Fin n):ContDiff ℝ ∞ (U i):=χ.contDiff.comp (st i)
  have ss:ContDiff ℝ ∞ S:=ContDiff.sum (fun i _=>su i)
  have pos(i:Fin n)(y:E3):0≤U i y:=χ.nonneg
  have size(i:Fin n)(y:E3):dist (T i y) 0=dist y (c i)/d:=by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr dp).le,←div_eq_inv_mul,←dist_eq_norm]
  refine ⟨F,ζ.contDiff.comp ss,fun _=>ζ.nonneg,?_,?_,?_⟩
  · rintro y ⟨i,hi⟩
    filter_upwards [isOpen_ball.mem_nhds (show y∈ball (c i) d from hi)] with z hz
    have one:U i z=1:=χ.one_of_mem_closedBall (by change dist (T i z) 0≤1;rw [size];exact (div_le_one dp).mpr (mem_ball.mp hz).le)
    have many:1≤S z:=one ▸ Finset.single_le_sum (fun j _=>pos j z) (Finset.mem_univ i)
    change ζ (S z)=0
    apply ζ.zero_of_le_dist
    change 1/2≤dist (S z) 0
    rw [dist_zero_right,Real.norm_of_nonneg (by linarith)]
    linarith
  · intro y far
    have zero(i:Fin n):U i y=0:=by
      apply χ.zero_of_le_dist
      change 2≤dist (T i y) 0;rw [size]
      exact (le_div_iff₀ dp).mpr (far i)
    have sum:S y=0:=Finset.sum_eq_zero fun i _=>zero i
    change ζ (S y)=1
    rw [sum];exact ζ.one_of_mem_closedBall (mem_closedBall_self ζ.rIn_pos.le)
  intro y v
  let I:=fun i:Fin n=>(ball (c i) (3*d)).indicator (fun _:E3=>(1:ℝ)) y
  have bound(i:Fin n):|fderiv ℝ (U i) y v|≤I i*((b/d)*‖v‖):=by
    by_cases inb:y∈ball (c i) (3*d)
    · rw [show I i=1 from indicator_of_mem inb _,one_mul]
      have td:=((hasFDerivAt_id (𝕜:=ℝ) y).sub_const (c i)).const_smul d⁻¹
      have df:=(((χ.contDiff (n:=1)).differentiable (by simp)) (T i y)).hasFDerivAt.comp y td
      change |fderiv ℝ ((χ:E3→ℝ) ∘ T i) y v|≤_
      rw [df.fderiv]
      change ‖fderiv ℝ (χ:E3→ℝ) (T i y) (d⁻¹ • v)‖≤_
      apply ((fderiv ℝ (χ:E3→ℝ) (T i y)).le_opNorm _).trans
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr dp).le]
      calc _≤b*(d⁻¹*‖v‖):=mul_le_mul_of_nonneg_right (db _) (by positivity)
           _=_:=by ring
    · rw [show I i=0 from indicator_of_notMem inb _,zero_mul]
      have dist':2*d<dist y (c i):=by have h:=le_of_not_gt (show ¬dist y (c i)<3*d from inb);linarith
      have nb:∀ᶠ z in 𝓝 y,2*d<dist z (c i):=(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds dist'
      have g:U i=ᶠ[𝓝 y] (fun _=>0):=nb.mono fun z hz=>χ.zero_of_le_dist (by
        change 2≤dist (T i z) 0;rw [size];exact (le_div_iff₀ dp).mpr hz.le)
      rw [g.fderiv_eq];simp
  have diff: fderiv ℝ S y=∑i:Fin n,fderiv ℝ (U i) y:=fderiv_fun_sum (fun i _=>(su i).differentiable (by simp) y)
  have bd:‖fderiv ℝ S y v‖≤(∑i:Fin n,I i)*((b/d)*‖v‖):=by
    rw [diff,sum_apply,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>bound i)
  have f:=(((ζ.contDiff (n:=1)).differentiable (by simp)) (S y)).hasFDerivAt.comp y ((ss.differentiable (by simp) y).hasFDerivAt)
  change ‖fderiv ℝ ((ζ:ℝ→ℝ) ∘ S) y v‖≤_
  rw [f.fderiv]
  change ‖fderiv ℝ (ζ:ℝ→ℝ) (S y) (fderiv ℝ S y v)‖≤_
  calc
    _≤_:= (fderiv ℝ (ζ:ℝ→ℝ) (S y)).le_opNorm _
    _≤k*((∑i:Fin n,I i)*((b/d)*‖v‖)):=mul_le_mul (dk _) bd (norm_nonneg _) kp.le
    _=(k*b/d)*(∑i:Fin n,I i)*‖v‖:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.there_are_smooth_euclidean_cutoffs_around_arbitrary_finite_ball_covers_with_uniform_first_derivative_cost
