import TwoAxisHelicoid.PaperBBClosedGaussPatch

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- The inverse of the actual complex Gauss logarithm on a normalized
closed half-plane. The two inverse laws include the boundary and do
not assert any properness of the physical height. -/
structure BBNormLogInverse (M : Type*) [TopologicalSpace M] (W F : M→ℂ) where
  param : ℂ→M
  continuous_param : ContinuousOn param {z : ℂ | 0≤z.re}
  right : ∀ z : ℂ,0≤z.re → F (param z)=z
  left : ∀ x : M,0≤(F x).re → param (F x)=x
  differentiable_height : DifferentiableOn ℂ (W ∘ param) {z : ℂ | 0<z.re}

/-- The half-plane inverse laws and continuity imply closed embeddedness
of the branch and proper physical embedding of its finite boundary. -/
def BBNormLogInverse.patch {M : Type*} [TopologicalSpace M] {W F : M→ℂ}
    (P : BBNormLogInverse M W F) (cw : Continuous W) (cf : Continuous F) : BBClosedGaussPatch M W := by
  let H := {z : ℂ | 0≤z.re}
  have image : P.param '' H = {x : M | 0≤(F x).re} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change 0≤(F (P.param z)).re
      rwa [P.right z hz]
    · exact fun hx=>⟨F x,hx,P.left x hx⟩
  have emb : IsEmbedding (H.domRestrict P.param) := by
    apply IsEmbedding.of_comp (continuousOn_iff_continuous_domRestrict.mp P.continuous_param) cf
    have e : F ∘ H.domRestrict P.param = (Subtype.val : H→ℂ) := funext (fun z=>P.right _ z.property)
    exact e ▸ IsEmbedding.subtypeVal
  have bound : Set.range (fun t : ℝ => P.param (t*I))={x : M | (F x).re=0} := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      change (F (P.param ((t:ℂ)*I))).re=0
      rw [P.right _ (by simp)]
      simp
    · intro hx
      have xr : (F x).re=0 := hx
      have eq : ((F x).im:ℂ)*I=F x := by apply Complex.ext <;> simp [xr]
      exact ⟨(F x).im,(congrArg P.param eq).trans (P.left x xr.ge)⟩
  have incl : closure {z : ℂ | 0<z.re}⊆H := closure_minimal
    (fun z hz=>(show 0<z.re from hz).le) (isClosed_le continuous_const continuous_re)
  refine { param := P.param
           separator := fun x => (F x).re
           continuous_separator := continuous_re.comp cf
           closed_param := ?_
           closed_image := image
           boundary := bound
           holomorphic := ⟨P.differentiable_height,?_⟩ }
  · refine ⟨emb,?_⟩
    rw [Set.range_domRestrict,image]
    exact isClosed_le continuous_const (continuous_re.comp cf)
  · exact cw.comp_continuousOn (P.continuous_param.mono incl)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BBNormLogInverse.patch
