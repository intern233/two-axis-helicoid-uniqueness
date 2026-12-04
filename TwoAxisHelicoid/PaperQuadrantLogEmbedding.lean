import TwoAxisHelicoid.PaperCutLeafLogarithm
import TwoAxisHelicoid.PaperGlueRadialTimeStrips

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- A continuous quadrant in the cut leaf with the prescribed
exponential planar projection is a topological embedding. Its global
ordinary logarithm recovers both coordinates on the entire quadrant. -/
theorem projected_log_quadrant_is_embedded {M:Type*}[TopologicalSpace M]
    (Q:C(Ici (0:ℝ)×Ici (0:ℝ),M)){U:Set M}(inside:∀z,Q z∈U)
    (L:M→ℂ)(cl:ContinuousOn L U)(P:M→ℂ)(logarithm:∀v∈U,Complex.exp (L v)=P v)
    {k:ℝ}(kn:k≠0){p:ℂ}
    (proj:∀z:Ici (0:ℝ)×Ici (0:ℝ),P (Q z)=Complex.exp (((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I)*p):
    Topology.IsEmbedding Q ∧ ∃a:ℂ,∀z:Ici (0:ℝ)×Ici (0:ℝ),
      L (Q z)=((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I+a:=by
  let B:=Ici (0:ℝ)
  let _ :PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_Ici (𝕜:=ℝ) (0:ℝ)).isPreconnected
  let o:B:=⟨0,by change (0:ℝ)≤0;exact le_rfl⟩
  let a:=L (Q (o,o))
  have pa:Complex.exp a=p:=by
    change Complex.exp (L (Q (o,o)))=p
    rw [logarithm _ (inside _),proj];simp [o]
  let f(z:B×B):ℂ:=((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I+a
  have cf:Continuous f:=by dsimp only [f];fun_prop
  have localExp:IsLocallyInjective Complex.exp:=by
    intro x
    let W:={z:ℂ| -Real.pi<(z-x).im ∧ (z-x).im<Real.pi}
    have op:IsOpen W:=(isOpen_lt continuous_const (continuous_im.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_im.comp (continuous_id.sub continuous_const)) continuous_const)
    refine ⟨W,op,by simp [W,Real.pi_pos],?_⟩
    intro z hz w hw eq
    have d:Complex.exp (z-x)=Complex.exp (w-x):=by simp only [Complex.exp_sub,eq]
    exact sub_left_inj.mp (Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.1 hz.2.le hw.1 hw.2.le d)
  have exactLog:L ∘ Q=f:=(T2Space.isSeparatedMap Complex.exp).eq_of_comp_eq localExp
    (cl.comp_continuous Q.continuous inside) cf (by
      funext z;change Complex.exp (L (Q z))=Complex.exp (_+a)
      rw [logarithm _ (inside _),proj,Complex.exp_add _ a,pa]) (o,o) (by simp [f,o,a])
  let get(v:U):B×B:=(⟨max 0 (L v-a).re,show (0:ℝ) ≤ max 0 _ from le_max_left _ _⟩,
    ⟨max 0 ((L v-a).im/k),show (0:ℝ) ≤ max 0 _ from le_max_left _ _⟩)
  have cg:Continuous get:=by
    have ll:Continuous (fun v:U=>L v-a):=(continuousOn_iff_continuous_domRestrict.mp cl).sub continuous_const
    exact ((continuous_const.max (continuous_re.comp ll)).subtype_mk _).prodMk
      ((continuous_const.max ((continuous_im.comp ll).div_const k)).subtype_mk _)
  let G(z:B×B):U:=⟨Q z,inside z⟩
  have cG:Continuous G:=Q.continuous.subtype_mk _
  have left:LeftInverse get G:=by
    intro z
    have logv:L (Q z)-a=((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I:=by
      rw [show L (Q z)=f z from congrFun exactLog z];dsimp [f];ring
    apply Prod.ext <;> apply Subtype.ext
    · change max 0 (L (Q z)-a).re=(z.1:ℝ)
      rw [logv];simp [max_eq_right (show 0≤(z.1:ℝ) from z.1.2)]
    · change max 0 ((L (Q z)-a).im/k)=(z.2:ℝ)
      rw [logv];simp [kn,max_eq_right (show 0≤(z.2:ℝ) from z.2.2),mul_div_cancel_left₀]
  have emb:Topology.IsEmbedding G:=Topology.IsEmbedding.of_leftInverse left cg cG
  exact ⟨Topology.IsEmbedding.subtypeVal.comp emb,a,fun z=>congrFun exactLog z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.projected_log_quadrant_is_embedded
