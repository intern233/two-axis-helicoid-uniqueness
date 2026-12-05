import TwoAxisHelicoid.PaperTrueHarmonicExhaustionReconnectsBothArmsAtOnePhysicalRadialPoint
import TwoAxisHelicoid.PaperFirstMergerWindowsForBothSpecifiedOriginalComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology NNReal

/-- At any real normalized first reconnection, two specified original
components reach the very same high-curvature radial contact inside any
prescribed narrow spherical shell. -/
theorem PhysicalFirstMergerSequence.simultaneous_true_radial_contact_for_both_designated_arms
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)(i:ℕ){δ:ℝ}(dp:0<δ)(ds:δ≤1)
    (η:ℝ≥0)(ep:0<η):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun w=>a i • X w
    ‖Y core‖<1-δ→‖Y (D.point i)‖<1-δ→
    ∃W:FirstMergerTwoArmWindow core (D.point i) Y (1-δ) (1+δ) η,
      W.edge∈closure (connectedComponentIn W.domain core) ∧ W.edge∈closure (connectedComponentIn W.domain (D.point i)) ∧
      1/2<‖X W.edge‖*surfaceCurvatureScale s.position W.edge ∧
      ∀N:E3→E3,IsGeometricUnitNormalField s.image N→N (X W.edge)=‖X W.edge‖⁻¹ • X W.edge ∨ N (X W.edge)= -(‖X W.edge‖⁻¹ • X W.edge):=by
  intro X Y cb qb
  let A:ℝ:=(a i)^2
  let h:=A⁻¹
  let ε:ℝ:=δ/8*h
  let f:=fun w=>‖X w‖^2
  have ap:0<A:=sq_pos_of_pos (D.positive i)
  have hp:0<h:=inv_pos.mpr ap
  have hp':A*h=1:=mul_inv_cancel₀ ap.ne'
  have epos:0<ε:=mul_pos (by positivity) hp
  have mag:A*ε=δ/8:=by dsimp only [ε];rw [mul_left_comm,hp',mul_one]
  have scaled(w:s.carrier):‖Y w‖^2=A*f w:=by change ‖a i • X w‖^2=(a i)^2*‖X w‖^2;rw [norm_smul,Real.norm_of_nonneg (D.positive i).le,mul_pow]
  have ballrep(b:ℝ): {w|f w<b}=Y ⁻¹' ball 0 (Real.sqrt (A*b)):=by
    ext w
    change f w<b ↔ _
    rw [←mul_lt_mul_iff_right₀ ap,←scaled,Set.mem_preimage,mem_ball_zero_iff]
    exact (Real.lt_sqrt (norm_nonneg _)).symm
  have sep:D.point i∉connectedComponentIn {w|f w<h} core:=by
    rw [ballrep h,hp',Real.sqrt_one]
    exact fun hit=>lt_irrefl 1 ((D.exactOpen i 1).mp hit)
  have above(b:ℝ)(hb:h<b):D.point i∈connectedComponentIn {w|f w<b} core:=by
    rw [ballrep b]
    apply (D.exactOpen i _).mpr
    apply (Real.lt_sqrt (show (0:ℝ)≤1 by norm_num)).mpr
    have bound:1<A*b:=hp' ▸ mul_lt_mul_of_pos_left hb ap
    simpa only [one_pow] using bound
  have inner(w:s.carrier)(ws:‖Y w‖<1-δ):f w<h-3*ε:=by
    apply (mul_lt_mul_iff_right₀ ap).mp
    rw [←scaled,mul_sub,hp',←mul_assoc,mul_comm A (3:ℝ),mul_assoc,mag]
    have sq:= (sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr ds)).mpr ws
    nlinarith only [sq,mul_nonneg dp.le (sub_nonneg.mpr ds),dp]
  have outer(w:s.carrier)(ws:f w<h+3*ε):‖Y w‖<1+δ:=by
    have b:=mul_lt_mul_of_pos_left ws ap
    rw [←scaled,mul_add,hp',←mul_assoc,mul_comm A (3:ℝ),mul_assoc,mag] at b
    apply (sq_lt_sq₀ (norm_nonneg _) (by linarith only [dp]:0≤1+δ)).mp
    nlinarith only [b,dp,sq_nonneg δ]
  obtain ⟨g,c,o,ct,bound,low,up,eq,apart,left,right,high,normal⟩:=
    s.one_common_radial_mark_of_arbitrarily_close_harmonic_reconnection core (D.point i) epos (inner core cb) (inner _ qb) sep above
  let H:Set s.carrier:={w|g w<c}
  let V:=Y ⁻¹' ball 0 (1+δ)
  have vo:IsOpen V:=isOpen_ball.preimage ((continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous))
  have inc:Y ⁻¹' ball 0 (1-δ)⊆H:=by
    intro w wh
    have b:=inner w (mem_ball_zero_iff.mp wh)
    change g w<c
    linarith only [b,low,(abs_lt.mp (bound w)).2]
  have sub(w:s.carrier)(gw:g w≤c):w∈V:=by
    apply mem_ball_zero_iff.mpr;apply outer
    linarith only [gw,up,(abs_lt.mp (bound w)).1]
  obtain ⟨W,wo,ow,wsub,short⟩:=small_open_material_windows_with_uniformly_short_physical_arcs s (a i) o (vo.mem_nhds (sub o eq.le)) η ep
  obtain ⟨l,lw,lh⟩:=mem_closure_iff.mp left W wo ow
  obtain ⟨r,rw',rh⟩:=mem_closure_iff.mp right W wo ow
  have edge:1-δ≤‖Y o‖:=le_of_not_gt fun bad=>(lt_irrefl c) (lt_of_eq_of_lt eq.symm (show g o<c from inc (mem_ball_zero_iff.mpr bad)))
  exact ⟨⟨H,isOpen_lt ct continuous_const,inc,fun w gh=>sub w (show g w<c from gh).le,apart,W,wo,wsub,l,r,o,
    ⟨lh,lw⟩,⟨rh,rw'⟩,⟨ow,edge⟩,short⟩,left,right,high,normal⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalFirstMergerSequence.simultaneous_true_radial_contact_for_both_designated_arms

