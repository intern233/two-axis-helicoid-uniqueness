import TwoAxisHelicoid.PaperContinuousSmoothSquare
import TwoAxisHelicoid.PaperQuadraticRootEquivalence
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! A continuous linear equivalence of genuine smooth quadratic line
bundles is automatically smooth when it intertwines the smooth square maps.
The underlying smooth structures are retained; no transported smoothness
assumption is inserted into the conclusion. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable {B V H : Type*} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [ChartedSpace H B] (I : ModelWithCorners ℝ V H)
variable (E F : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E I]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F]
  [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F I]

variable (Q : Bundle.TotalSpace ℂ E → ℂ) (P : Bundle.TotalSpace ℂ F → ℂ)
variable (hQ : ContMDiff (I.prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ Q)
  (hP : ContMDiff (I.prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ P)
  (hQhom : ∀ (b : B) (a : ℂ) (v : E b), Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩)
  (hPhom : ∀ (b : B) (a : ℂ) (v : F b), P ⟨b,a • v⟩=a^2*P ⟨b,v⟩)
  (hQsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩))
  (hPsurj : ∀ b,Function.Surjective (fun v : F b => P ⟨b,v⟩))
variable (G : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F)
  (hG : ∀ b,∃ g : E b ≃ₗ[ℂ] F b,∀ v : E b,G ⟨b,v⟩=⟨b,g v⟩)
  (hPG : ∀ v,P (G v)=Q v)

omit [∀ b,Module ℝ (E b)] [∀ b,Module ℝ (F b)] [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] in
include hG in
theorem quadraticLineEquiv_base (v : Bundle.TotalSpace ℂ E) : (G v).1=v.1 := by
  obtain ⟨g,hg⟩ := hG v.1
  rw [hg]

omit [∀ b,Module ℝ (E b)] [∀ b,Module ℝ (F b)] [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] in
include hG in
theorem quadraticLineEquiv_smul (b : B) (a : ℂ) (v : E b) :
    G ⟨b,a • v⟩=⟨b,a • (hG b).choose v⟩ := by
  rw [(hG b).choose_spec,map_smul]

omit [∀ b,Module ℝ (E b)] [∀ b,Module ℝ (F b)] [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] in
include hG in
theorem quadraticLineEquiv_inverse_linear :
    ∀ b,∃ g : F b ≃ₗ[ℂ] E b,∀ v : F b,G.symm ⟨b,v⟩=⟨b,g v⟩ := by
  intro b
  obtain ⟨g,hg⟩ := hG b
  refine ⟨g.symm,?_⟩
  intro v
  apply G.injective
  rw [G.apply_symm_apply,hg,g.apply_symm_apply]

omit [∀ b,IsScalarTower ℝ ℂ (E b)] [∀ b,IsScalarTower ℝ ℂ (F b)] in
include hQ hP hQhom hPhom hQsurj hPsurj hG hPG in
theorem quadraticLineEquiv_contMDiff :
    ContMDiff (I.prod 𝓘(ℝ,ℂ)) (I.prod 𝓘(ℝ,ℂ)) ∞ G := by
  intro x
  let b := x.1
  let e := trivializationAt ℂ E b
  let f := trivializationAt ℂ F b
  have he : b∈e.baseSet := mem_baseSet_trivializationAt ℂ E b
  have hf : b∈f.baseSet := mem_baseSet_trivializationAt ℂ F b
  let s : B → Bundle.TotalSpace ℂ E := fun y => ⟨y,e.symm y 1⟩
  let t : B → Bundle.TotalSpace ℂ F := fun y => ⟨y,f.symm y 1⟩
  let a : B → ℂ := fun y => (f (G (s y))).2
  let q : B → ℂ := Q ∘ s
  let p : B → ℂ := P ∘ t
  have hs : ContMDiffAt I (I.prod 𝓘(ℝ,ℂ)) ∞ s b := by
    have hh := (e.contMDiffOn_symm (IB:=I) (n:=∞)).contMDiffAt
      (e.open_target.mem_nhds (show (b,(1:ℂ))∈e.target from e.mem_target.mpr he))
    apply (hh.comp b (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact e.mk_symm hy 1
  have ht : ContMDiffAt I (I.prod 𝓘(ℝ,ℂ)) ∞ t b := by
    have hh := (f.contMDiffOn_symm (IB:=I) (n:=∞)).contMDiffAt
      (f.open_target.mem_nhds (show (b,(1:ℂ))∈f.target from f.mem_target.mpr hf))
    apply (hh.comp b (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [f.open_baseSet.mem_nhds hf] with y hy
    exact f.mk_symm hy 1
  have hqs : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ q b := (hQ (s b)).comp b hs
  have hps : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ p b := (hP (t b)).comp b ht
  have hpn : p b≠0 := quadraticLineCoefficient_ne_zero F P hPhom hPsurj f ⟨b,hf⟩
  have hqn : q b≠0 := quadraticLineCoefficient_ne_zero E Q hQhom hQsurj e ⟨b,he⟩
  have hsq : ∀ᶠ y in 𝓝 b,a y^2*p y=q y := by
    filter_upwards [e.open_baseSet.mem_nhds he,f.open_baseSet.mem_nhds hf] with y hey hfy
    have hb : (G (s y)).1=y := quadraticLineEquiv_base E F G hG (s y)
    obtain ⟨g,hg⟩ := hG y
    change (f (G ⟨y,e.symm y 1⟩)).2^2*P ⟨y,f.symm y 1⟩=Q ⟨y,e.symm y 1⟩
    rw [hg,← hPG ⟨y,e.symm y 1⟩,hg]
    exact (quadraticLineCoefficient_factor F P hPhom f y hfy (g (e.symm y 1))).symm
  have hac : ContinuousAt a b := by
    apply ContinuousAt.snd
    apply ContinuousAt.comp (f:=fun y => G (s y))
    · apply f.continuousAt
      rw [f.mem_source,quadraticLineEquiv_base E F G hG]
      exact hf
    · exact G.continuous.continuousAt.comp hs.continuousAt
  have han : a b≠0 := by
    intro hz
    have h := hsq.self_of_nhds
    rw [hz,zero_pow (by norm_num),zero_mul] at h
    exact hqn h.symm
  have has : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ a b := by
    apply continuous_square_contMDiffAt I hac han
    have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1/z.2) (q b,p b) := by
      have hcdiv : ContDiffAt ℂ ∞ (fun z : ℂ × ℂ => z.1/z.2) (q b,p b) :=
        contDiffAt_fst.div contDiffAt_snd hpn
      exact hcdiv.restrict_scalars ℝ
    apply (hdiv.contMDiffAt.comp b (hqs.prodMk_space hps)).congr_of_eventuallyEq
    filter_upwards [hsq,hps.continuousAt.eventually_ne hpn] with y hy hpy
    exact (eq_div_iff hpy).mpr hy
  have hbG : G x∈f.source := by
    rw [f.mem_source,quadraticLineEquiv_base E F G hG]
    exact hf
  rw [f.contMDiffAt_iff hbG]
  refine ⟨?_,?_⟩
  · simpa only [quadraticLineEquiv_base E F G hG] using
      (contMDiff_proj (F:=ℂ) (E:=E) (IB:=I) (n:=∞) x)
  have heX : x∈e.source := e.mem_source.mpr he
  have hcoord := ((e.contMDiffOn (IB:=I) (n:=∞)).contMDiffAt (e.open_source.mem_nhds heX)).snd
  have hproj := contMDiff_proj (F:=ℂ) (E:=E) (IB:=I) (n:=∞) x
  have hcmul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1*z.2) := contDiff_fst.mul contDiff_snd
  have hmul := hcmul.contMDiff.contMDiffAt.comp x ((has.comp x hproj).prodMk_space hcoord)
  apply hmul.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds heX,
    hproj.continuousAt.eventually (f.open_baseSet.mem_nhds hf)] with y hey hfy
  obtain ⟨g,hg⟩ := hG y.1
  have hy : y.2=(e y).2 • e.symm y.1 1 := by
    calc
      y.2=e.symm y.1 (e y).2 := (e.symm_apply_apply_mk (e.mem_source.mp hey) y.2).symm
      _=(e y).2 • e.symm y.1 1 := by
        simpa using (e.continuousLinearEquivAt ℂ y.1 (e.mem_source.mp hey)).symm.map_smul (e y).2 (1:ℂ)
  change (f (G y)).2=a y.1*(e y).2
  have gy : G y=⟨y.1,g y.2⟩ := hg y.2
  rw [gy,hy,map_smul]
  rw [(f.linear ℂ hfy).map_smul]
  change (e y).2*(f ⟨y.1,g (e.symm y.1 1)⟩).2=a y.1*(e y).2
  rw [mul_comm]
  congr 1
  exact (congrArg (fun v : Bundle.TotalSpace ℂ F => (f v).2) (hg (e.symm y.1 1))).symm

omit [∀ b,IsScalarTower ℝ ℂ (E b)] [∀ b,IsScalarTower ℝ ℂ (F b)] in
include hQ hP hQhom hPhom hQsurj hPsurj hG hPG in
theorem quadraticLineEquiv_symm_contMDiff :
    ContMDiff (I.prod 𝓘(ℝ,ℂ)) (I.prod 𝓘(ℝ,ℂ)) ∞ G.symm := by
  apply quadraticLineEquiv_contMDiff I F E P Q hP hQ hPhom hQhom hPsurj hQsurj
    G.symm (quadraticLineEquiv_inverse_linear E F G hG)
  intro v
  simpa using (hPG (G.symm v)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticLineEquiv_contMDiff
