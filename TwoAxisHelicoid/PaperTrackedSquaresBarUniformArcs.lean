import TwoAxisHelicoid.PaperUniformSquareArcIntersection
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold
open scoped Topology ContDiff Manifold unitInterval

/-- A uniformly limiting arc from a regular plane point into the open
side must meet an approximating obstacle: arbitrarily low squares from
that same obstacle span one fixed projection window. No lifting or
separation assumption on the approximating arcs is used. -/
theorem low_tracked_squares_block_uniformly_approaching_arcs
    {ι:Type*} {l:Filter ι} (Surf:ι→Set E3)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (split:∀ v:E3,‖v‖≤‖P v‖+|T v|)
    (γ:C(unitInterval,E3)) (γ':ι→C(unitInterval,E3)) (conv:TendstoUniformly (fun j t=>γ' j t) γ l)
    (zero:T (γ 0)=0) (pos:∀ t:unitInterval,0<t → 0<T (γ t))
    {w:ℝ} (wp:0<w)
    (squares:∀ h:ℝ,0<h → ∃ (D:C(unitInterval×unitInterval,E3)) (d:ι→C(unitInterval×unitInterval,E3)),
      (∀ z,0<T (D z) ∧ T (D z)<h) ∧
      (∀ t,(P (D (0,t))).re=(P (γ 0)).re-w ∧ (P (D (1,t))).re=(P (γ 0)).re+w) ∧
      (∀ t,(P (D (t,0))).im=(P (γ 0)).im-w ∧ (P (D (t,1))).im=(P (γ 0)).im+w) ∧
      TendstoUniformly (fun j t=>d j t) D l ∧ (∀ᶠ j in l,∀ z,d j z∈Surf j)) :
    ∀ᶠ j in l,∃ t,γ' j t∈Surf j := by
  have c:(Continuous fun t:unitInterval=>P (γ t)):=P.continuous.comp γ.continuous
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp (c.continuousAt.preimage_mem_nhds (ball_mem_nhds _ wp) :
    (fun t:unitInterval=>P (γ t)) ⁻¹' ball (P (γ 0)) w ∈ 𝓝 0)
  let a:=min (δ/2) (1/2:ℝ)
  have ap:0<a:=lt_min (half_pos dp) (by norm_num)
  have ad:a<δ:=(min_le_left _ _).trans_lt (half_lt_self dp)
  let u:unitInterval:=⟨a,ap.le,(min_le_right _ _).trans (by norm_num)⟩
  let ρ:C(unitInterval,unitInterval):=⟨fun t=>u*t,continuous_const.mul continuous_id⟩
  have r0:ρ 0=0:=mul_zero _
  have r1:ρ 1=u:=mul_one _
  have clip (t:unitInterval):dist (P (γ (ρ t))) (P (γ 0))<w:=by
    apply small
    change |a*(t:ℝ)-0|<δ
    rw [sub_zero,abs_of_nonneg (mul_nonneg ap.le t.2.1)]
    exact (show a*(t:ℝ)≤a from by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 ap.le).trans_lt ad
  have bx(t:unitInterval):|(P (γ (ρ t))).re-(P (γ 0)).re|<w:=
    (Complex.abs_re_le_norm (P (γ (ρ t))-P (γ 0))).trans_lt (by simpa only [dist_eq_norm] using clip t)
  have by'(t:unitInterval):|(P (γ (ρ t))).im-(P (γ 0)).im|<w:=
    (Complex.abs_im_le_norm (P (γ (ρ t))-P (γ 0))).trans_lt (by simpa only [dist_eq_norm] using clip t)
  obtain ⟨D,d,height,re,im,ud,inds⟩:=squares (T (γ u)) (pos u ap)
  let axes:=fun q:E3=>(![(P q).re,(P q).im,T q]:Fin 3→ℝ)
  have ca:Continuous axes:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp P.continuous
    · exact Complex.continuous_im.comp P.continuous
    · exact T.continuous
  have ia:Injective axes:=by
    intro y z eq
    have pr:P y=P z:=Complex.ext (congrFun eq 0) (congrFun eq 1)
    have hT:T y=T z:=congrFun eq 2
    have b:=split (y-z)
    rw [map_sub,map_sub,pr,hT,sub_self,sub_self,norm_zero,abs_zero,add_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  have coll:=uniformly_approximated_square_arc_intersect axes ca ia d (fun j=>(γ' j).comp ρ) ud (conv.comp ρ)
    (D:=D) (γ:=γ.comp ρ)
    (by intro s t;change (P (D (0,s))).re < (P (γ (ρ t))).re;rw [(re s).1];linarith [(abs_lt.mp (bx t)).1])
    (by intro s t;change (P (γ (ρ t))).re < (P (D (1,s))).re;rw [(re s).2];linarith [(abs_lt.mp (bx t)).2])
    (by intro s t;change (P (D (s,0))).im < (P (γ (ρ t))).im;rw [(im s).1];linarith [(abs_lt.mp (by' t)).1])
    (by intro s t;change (P (γ (ρ t))).im < (P (D (s,1))).im;rw [(im s).2];linarith [(abs_lt.mp (by' t)).2])
    (by intro z;change T (γ (ρ 0))<T (D z);rw [r0,zero];exact (height z).1)
    (by intro z;change T (D z)<T (γ (ρ 1));rw [r1];exact (height z).2)
  filter_upwards [coll,inds] with j cross inS
  obtain ⟨z,t,eq⟩:=cross
  exact ⟨ρ t,eq ▸ inS z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.low_tracked_squares_block_uniformly_approaching_arcs
