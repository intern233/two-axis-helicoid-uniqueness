import TwoAxisHelicoid.PaperTheTrueInterleavedOriginalMacroscopicSheetsHaveSharpSmallVerticalSeparationOnEachCompleteTurn
import TwoAxisHelicoid.TwoAxisSingularLimitLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The true intermediate sheet, sandwiched between ordered genuine
turns, inherits sublinear separation on a fixed macroscopic angular ray.
In particular its spatial separation tends to zero with the curvature
length even at a fixed nonzero physical radius. -/
theorem universal_square_root_turn_gap_for_the_actual_interleaved_original_sheet :
    ∃n:ℕ,∃M:ℝ,24≤n ∧ 8≤M ∧
    ∀{s:PaperSurface}{ν:E3→E3}{a:ℝ}{q:s.carrier}{ℓ L σ:ℝ},
      0<ℓ → 0<L → 0<σ → σ≤1/2 →
      ∀P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L (n+4) σ,
      let φ:=P.first.α+2*Real.pi+2*Real.pi*((n/2:ℕ):ℝ)
      φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n+4-1:ℕ):ℝ)-Real.pi/2) ∧
      ∀r:ℝ,M*ℓ≤r → M*r≤L/2 →
        let h:=P.first.u ((Real.log r:ℂ)+(φ:ℂ)*I)
        |h-P.secondHeight (r,φ)|≤8*Real.pi*σ*Real.sqrt r*Real.sqrt (M*ℓ):=by
  obtain ⟨n,M,turns,large,sep⟩:=almostFlatMultigraph_sublinear_sqrt_sep
  refine ⟨n,M,turns,large,?_⟩
  intro s ν a q ℓ L σ lp Lp sp small P φ
  let G:=P.first
  let α:=G.α+2*Real.pi
  let full:=almostFlatLogRegion (ℓ/4) L G.α (n+4)
  have pp:=Real.pi_pos
  have mp:0<M:=by linarith only [large]
  have N:((n+4:ℕ):ℝ)=(n:ℝ)+4:=by push_cast;rfl
  have last:((n+4-1:ℕ):ℝ)=(n:ℝ)+3:=by exact_mod_cast (by omega:n+4-1=n+3)
  have NM:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.sub_le n 1
  have mid:((n/2:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.div_le_self n 2
  have non:0≤((n/2:ℕ):ℝ):=Nat.cast_nonneg _
  have ang:φ∈Ioo (G.α+Real.pi/2) (G.α+2*Real.pi*((n+4-1:ℕ):ℝ)-Real.pi/2):=by
    dsimp only [φ]
    rw [last]
    constructor <;> nlinarith only [pp,mul_nonneg pp.le non,mul_le_mul_of_nonneg_left mid pp.le]
  refine ⟨ang,?_⟩
  intro r inner outer h
  let R:=M*ℓ
  have Rp:0<R:=mul_pos mp lp
  have rp:=Rp.trans_le inner
  have minR:ℓ<R:=by dsimp [R];nlinarith only [mul_le_mul_of_nonneg_right large lp.le,lp]
  have maxr:r<L/2:=by nlinarith only [mul_le_mul_of_nonneg_right large rp.le,outer,rp]
  have sub:almostFlatLogRegion ℓ (L/2) α n ⊆ full:=by
    intro w hw
    refine ⟨(Real.log_lt_log (by positivity) (show ℓ/4<ℓ by linarith only [lp])).trans hw.1,hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [Lp])),?_,?_⟩
    · have lo:G.α+2*Real.pi<w.im:=hw.2.2.1
      linarith only [lo,pp]
    · rw [N]
      have high:w.im<G.α+2*Real.pi+2*Real.pi*(n:ℝ):=hw.2.2.2
      linarith only [high,pp]
  have flip:=(almostFlatMultigraph_flip_z G.graph).mono sub sp.le le_rfl
  let z:=fun t θ:ℝ=>(Real.log t:ℂ)+(θ:ℂ)*I
  have params(w:ℂ):z (Real.exp w.re) w.im=w:=by simp [z,Complex.re_add_im]
  have shift(t θ:ℝ):z t (θ+2*Real.pi)=z t θ+logarithmicGraphStep:=by
    dsimp [z,logarithmicGraphStep];push_cast;ring
  have turnPos(w:ℂ)(hw:w∈almostFlatLogRegion ℓ (L/2) α (n-1)):0<sublinearSepSeparation (-G.u) w:=by
    have ri:ℓ<Real.exp w.re:=(Real.log_lt_iff_lt_exp lp).mp hw.1
    have ro:Real.exp w.re<L/2:=(Real.lt_log_iff_exp_lt (by positivity)).mp hw.2.1
    have ph: w.im∈Ioo (G.α+Real.pi/2) (G.α+2*Real.pi*((n+4-1:ℕ):ℝ)-Real.pi/2):=by
      rw [last]
      have hi:w.im<G.α+2*Real.pi+2*Real.pi*((n-1:ℕ):ℝ):=hw.2.2.2
      have lo:G.α+2*Real.pi<w.im:=hw.2.2.1
      constructor <;> nlinarith only [lo,hi,pp,mul_le_mul_of_nonneg_left NM pp.le]
    obtain ⟨low,high⟩:=P.data.2.2.2.1 (Real.exp w.re,w.im) ⟨⟨by linarith only [lp,ri],by linarith only [ro,Lp]⟩,ph⟩
    have order:=low.trans high
    change G.u (z (Real.exp w.re) (w.im+2*Real.pi))<G.u (z (Real.exp w.re) w.im) at order
    rw [shift,params] at order
    change 0< -G.u (w+logarithmicGraphStep)- -G.u w
    linarith
  have midang:φ∈Icc (α+2*Real.pi*((n/2:ℕ):ℝ)) (α+2*Real.pi*((n/2:ℕ):ℝ)+2*Real.pi):=⟨le_rfl,by dsimp [α,φ];linarith only [pp]⟩
  have exact:=sep lp sp small flip turnPos R r le_rfl inner outer φ midang
  have center:(α:ℂ)+2*(Real.pi:ℂ)*(((n/2:ℕ):ℝ):ℂ)=(φ:ℂ):=by dsimp [φ,α];push_cast;ring
  rw [center] at exact
  change sublinearSepSeparation (-G.u) (z r φ)≤4*Real.sqrt (r/R)*sublinearSepSeparation (-G.u) (z R φ) at exact
  have ordered(t:ℝ)(ht:ℓ<t)(lt:t<L/2):G.u (z t (φ+2*Real.pi))<P.secondHeight (t,φ) ∧ P.secondHeight (t,φ)<G.u (z t φ):=
    P.data.2.2.2.1 (t,φ) ⟨⟨by linarith only [lp,ht],by linarith only [lt,Lp]⟩,ang⟩
  have Ro:=inner.trans_lt maxr
  have limits(θ:ℝ)(θh:θ∈Ioo (G.α+Real.pi/2) (G.α+2*Real.pi*((n+4-1:ℕ):ℝ)-Real.pi/2)):
      G.α<θ ∧ θ+2*Real.pi<G.α+2*Real.pi*((n+4:ℕ):ℝ):=by
    rw [N]
    have h':=θh.2
    rw [last] at h'
    constructor <;> linarith only [θh.1,h',pp]
  have cap:=genuine_multigraph_height_changes_by_at_most_slope_times_circumference G.graph sp.le Rp
    (Real.log_lt_log (by positivity) (by linarith only [lp,minR])) (Real.log_lt_log Rp (by linarith only [Ro,Lp])) (limits φ ang).1 (limits φ ang).2
  change |G.u (z R (φ+2*Real.pi))-G.u (z R φ)|≤2*Real.pi*(σ*R) at cap
  have conv(t:ℝ):sublinearSepSeparation (-G.u) (z t φ)=G.u (z t φ)-G.u (z t (φ+2*Real.pi)):=by
    rw [shift];change -G.u _- -G.u _=G.u _-G.u _;ring
  rw [conv,conv] at exact
  have sep0:=mul_le_mul_of_nonneg_left ((neg_le_abs _).trans cap) (show 0≤4*Real.sqrt (r/R) by positivity)
  have ord:=ordered r (minR.trans_le inner) maxr
  rw [abs_of_pos (sub_pos.mpr ord.2)]
  have bnd:G.u (z r φ)-P.secondHeight (r,φ)≤4*Real.sqrt (r/R)*(2*Real.pi*(σ*R)):=by linarith only [ord.1,exact,sep0]
  rw [Real.sqrt_div rp.le] at bnd
  convert bnd using 1
  field_simp [Real.sqrt_ne_zero'.mpr Rp]
  dsimp only [R]
  ring_nf
  rw [Real.sq_sqrt (show 0≤M*ℓ from Rp.le)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.universal_square_root_turn_gap_for_the_actual_interleaved_original_sheet

