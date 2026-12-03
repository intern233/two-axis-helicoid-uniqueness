import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace

/-- A physical normal graph window pulls back through an arbitrary continuous parametrization. The chosen orientation may change between components. Heights transform with the actual unit-normal sign. -/
theorem pullback_normal_seed_window {ι Z W M:Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [TopologicalSpace M] {l:Filter ι} (Y:ι→M→E3) (X V:W→E3)
    {K:Set Z} (kc:IsCompact K) (g:Z→W) (cg:ContinuousOn g K)
    (X' V':Z→E3) (sign:Z→ℝ) (cSign:ContinuousOn sign K)
    (orientation:∀ z∈K,|sign z|=1 ∧ X' z=X (g z) ∧ V' z=sign z • V (g z))
    (win:IsCompact (g '' K) → ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ w∈g '' K,∀ p:M,∀ t:ℝ,|t|<δ →
       Y i p=X w+t • V w →
       ∃ u:W→ℝ,∃ f:W→M,ContinuousOn u (g '' K) ∧ ContinuousOn f (g '' K) ∧
         u w=t ∧ f w=p ∧ ∀ y∈g '' K,|u y|<ε ∧ Y i (f y)=X y+u y • V y) :
    ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ z∈K,∀ p:M,∀ t:ℝ,|t|<δ →
       Y i p=X' z+t • V' z →
       ∃ u:Z→ℝ,∃ f:Z→M,ContinuousOn u K ∧ ContinuousOn f K ∧
         u z=t ∧ f z=p ∧ ∀ v∈K,|u v|<ε ∧ Y i (f v)=X' v+u v • V' v := by
  intro ε ep
  obtain ⟨δ,dp,ev⟩:=win (kc.image_of_continuousOn cg) ε ep
  refine ⟨δ,dp,?_⟩
  filter_upwards [ev] with i hi z hz p t small atSeed
  have square (q:Z) (hq:q∈K):sign q*sign q=1:=by
    have eq:=congrArg (fun x:ℝ=>x^2) (orientation q hq).1
    change |sign q|^2=(1:ℝ)^2 at eq
    rw [sq_abs,one_pow,pow_two] at eq
    exact eq
  have source:Y i p=X (g z)+(t*sign z) • V (g z):=by
    rw [atSeed,(orientation z hz).2.1,(orientation z hz).2.2,smul_smul]
  obtain ⟨u,f,cu,cf,us,fs,equation⟩:=hi (g z) ⟨z,hz,rfl⟩ p (t*sign z)
    (by rwa [abs_mul,(orientation z hz).1,mul_one]) source
  refine ⟨(fun v=>u (g v)*sign v),f ∘ g,(cu.comp cg (mapsTo_image _ _)).mul cSign,cf.comp cg (mapsTo_image _ _),?_,fs,?_⟩
  · change u (g z)*sign z=t
    rw [us,mul_assoc,square z hz,mul_one]
  · intro v hv
    obtain ⟨bound,physical⟩:=equation (g v) ⟨v,hv,rfl⟩
    constructor
    · change |u (g v)*sign v|<ε
      rwa [abs_mul,(orientation v hv).1,mul_one]
    · change Y i (f (g v))=_
      rw [physical,(orientation v hv).2.1,(orientation v hv).2.2,smul_smul,mul_assoc,square v hv,mul_one]

end TwoAxisHelicoid.Paper
