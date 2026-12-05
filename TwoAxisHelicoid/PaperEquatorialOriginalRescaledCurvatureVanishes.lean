import TwoAxisHelicoid.PaperOriginalScalesShareRegularPuncturedEquator
import TwoAxisHelicoid.PaperFlatRegularPlaneForbidsPersistentRawCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- For every target accuracy, one fixed equatorial cone on the original
physical surface has radius times curvature below that accuracy outside
a sufficiently large ball. -/
theorem regular_equator_on_all_scales_forces_vanishing_original_scaled_curvature
    (s:PaperSurface)
    {m:E3}(all:HasRegularCentralBlowdownEquator s m){ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃R>0,∀q:s.carrier,R≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
       ‖X q‖*surfaceCurvatureScale s.position q<ε:=by
  classical
  intro X
  let G(q:s.carrier):Prop:=‖X q‖*surfaceCurvatureScale s.position q<ε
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
  obtain ⟨ψ,P,L,l,A,more,finer,regular,_,outside,flat,reg0⟩:=all (a ∘ φ) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  let θ:=φ ∘ ψ
  have nz:x≠0:=by intro eq;rw [eq,norm_zero] at xn;exact zero_ne_one xn
  have reg:x∈L\P:=⟨flat.2.1 pe,fun bad=>nz (reg0 x bad pe)⟩
  apply flat_regular_plane_forbids_persistent_raw_center_curvature A finer regular outside flat reg pe
    (q ∘ θ) (conv.comp more.tendsto_atTop) ep
  intro i
  have b:ε≤‖X (q (θ i))‖*surfaceCurvatureScale s.position (q (θ i)):=le_of_not_gt (badq (θ i))
  have d:ε/‖X (q (θ i))‖≤ surfaceCurvatureScale s.position (q (θ i)):=(div_le_iff₀ (rp _)).mpr (b.trans_eq (mul_comm _ _))
  change ε*‖X (q (θ i))‖⁻¹≤ surfaceCurvatureScale s.position (q (θ i))
  simpa only [div_eq_mul_inv] using d
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_equator_on_all_scales_forces_vanishing_original_scaled_curvature

