import TwoAxisHelicoid.PaperOriginalScalesShareRegularPuncturedEquator
import TwoAxisHelicoid.PaperPuncturedEquatorRegularityQuantitativeCurvature
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Uniform control on the actual original end in a fixed open cone about
the central plane. The scale-invariant curvature bound is 32 and the
unoriented normal accuracy is prescribed independently in advance. -/
theorem regular_equator_on_all_scales_gives_original_normal_and_curvature_cone
    (s:PaperSurface){N:s.carrier→E3}(unit:∀q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(all:HasRegularCentralBlowdownEquator s m){ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃R>0,∀q:s.carrier,R≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
       ‖X q‖*surfaceCurvatureScale s.position q≤32 ∧ (‖N q-m‖<ε ∨ ‖N q+m‖<ε):=by
  classical
  intro X
  let G(q:s.carrier):Prop:=‖X q‖*surfaceCurvatureScale s.position q≤32 ∧ (‖N q-m‖<ε ∨ ‖N q+m‖<ε)
  by_contra missing
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i:=by dsimp [e];positivity
  have bad(i:ℕ):∃q:s.carrier,(i:ℝ)+1≤‖X q‖ ∧ |inner ℝ (‖X q‖⁻¹ • X q) m|<e i ∧ ¬G q:=by
    by_contra! no
    apply missing
    exact ⟨e i,ep' i,(i:ℝ)+1,by positivity,fun q h a=>no q h a⟩
  choose q far equ badq using bad
  let a(i:ℕ):=(‖X (q i)‖)⁻¹
  let f(i:ℕ):=a i • X (q i)
  have rp(i:ℕ):0<‖X (q i)‖:=lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have norm(i:ℕ):‖f i‖=1:=by
    change ‖a i • X (q i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (rp i).ne'
  obtain ⟨x,hx,φ,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (norm i))
  have xn:‖x‖=1:=mem_sphere_zero_iff_norm.mp hx
  have vanish:Tendsto (fun i=>|inner ℝ (f i) m|) atTop (𝓝 0):=
    squeeze_zero (fun i=>abs_nonneg _) (fun i=>(equ i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have pe:inner ℝ x m=0:=abs_eq_zero.mp (tendsto_nhds_unique (conv.inner tendsto_const_nhds).abs (vanish.comp inc.tendsto_atTop))
  obtain ⟨ψ,P,L,l,A,more,finer,regular,hits,outside,flat,reg0⟩:=all (a ∘ φ) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  let θ:=φ ∘ ψ
  have sh':Tendsto ((a ∘ φ) ∘ ψ) atTop (𝓝 0):=(sh.comp inc.tendsto_atTop).comp more.tendsto_atTop
  have hit:Tendsto (fun i=>a (θ i) • X (q (θ i))) (l:Filter ℕ) (𝓝 x):=(conv.comp more.tendsto_atTop).mono_left finer
  have nz:x≠0:=by intro eq;rw [eq,norm_zero] at xn;exact zero_ne_one xn
  have reg:x∈L\P:=⟨flat.2.1 pe,fun bad=>nz (reg0 x bad pe)⟩
  let n:=euclideanUnitChartNormal (A.patches x reg).position 0
  have sign:m=n ∨ m= -n:=A.given_normal_eq_chart_sign reg flat.1 (flat.2.2.2 x reg pe x (A.mem_leaf_self x))
  obtain ⟨t,tp,ns⟩:=raw_uniform_nearby_unoriented_normals finer A reg regular hits outside N unit orth ep
  obtain ⟨δ,dp,_,cv⟩:=raw_regular_punctured_equator_controls_conical_curvature s A finer sh' regular hits outside flat reg0
  have angle:|inner ℝ x m|≤δ*‖x‖:=by rw [pe,abs_zero,xn,mul_one];exact dp.le
  have rδ:0<δ*‖x‖:=by rwa [xn,mul_one]
  obtain ⟨i,cn,nn,l₁,l₂⟩:=((cv x nz angle).and (ns.and ((hit.eventually (ball_mem_nhds x rδ)).and
    (hit.eventually (ball_mem_nhds x tp))))).exists
  apply badq (θ i)
  constructor
  · have cur:=cn (q (θ i)) l₁
    rw [xn,div_one] at cur
    have scale:surfaceCurvatureScale (fun p=>a (θ i) • s.position p) (q (θ i))=
        ‖X (q (θ i))‖*surfaceCurvatureScale s.position (q (θ i)):=by
      have h:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap (θ i)) 0 (q (θ i))
      simpa only [sub_zero,a,inv_inv,div_eq_mul_inv,mul_comm] using h
    exact scale ▸ cur
  · have bound:=nn (q (θ i)) l₂
    change ‖N (q (θ i))-n‖<ε ∨ ‖N (q (θ i))+n‖<ε at bound
    rcases sign with eq|eq
    · rw [eq];exact bound
    · rw [eq,sub_neg_eq_add,←sub_eq_add_neg];exact bound.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_equator_on_all_scales_gives_original_normal_and_curvature_cone
