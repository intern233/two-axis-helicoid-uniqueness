import TwoAxisHelicoid.SignedCoreTubeCoordinate
import TwoAxisHelicoid.PaperStatements
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function
open scoped Topology RealInnerProductSpace

private def clippedHalfTurn (δ t : ℝ) : ℝ :=
  min 1 (max 0 (1/2+t/(2*δ)))

private theorem clippedHalfTurn_outside {δ t : ℝ} (dp:0<δ) (big:δ≤|t|) :
    ((clippedHalfTurn δ t : ℝ) : AddCircle (1:ℝ)) = 0 := by
  rcases le_abs.mp big with h|h
  · have div : (1/2 : ℝ) ≤ t/(2*δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have top : (1:ℝ) ≤ 1/2+t/(2*δ) := by linarith
    rw [clippedHalfTurn,max_eq_right (by linarith),min_eq_left top]
    exact AddCircle.coe_period 1
  · have div : t/(2*δ) ≤ -(1/2 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [clippedHalfTurn,max_eq_left (by linarith),min_eq_right (by norm_num)]
    rfl

private theorem clippedHalfTurn_midpoint {δ t : ℝ} (dp:0<δ) :
    (((clippedHalfTurn δ t : ℝ) : AddCircle (1:ℝ)) = ((1/2:ℝ):AddCircle (1:ℝ))) ↔ t=0 := by
  have half_ne : ((1/2 : ℝ):AddCircle (1:ℝ)) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩:= (AddCircle.coe_eq_zero_iff (p:=1)).mp h
    simp only [zsmul_eq_mul,mul_one] at hk
    have lo:(0:ℤ)<k := by exact_mod_cast (show (0:ℝ)<(k:ℝ) by linarith)
    have hi:k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<(1:ℝ) by linarith)
    omega
  by_cases outside:δ≤|t|
  · have notZero:t≠0 := by rintro rfl;rw [abs_zero] at outside;exact (not_lt_of_ge outside dp)
    exact ⟨fun eq => (half_ne (eq.symm.trans (clippedHalfTurn_outside dp outside))).elim,fun h => (notZero h).elim⟩
  · have near := abs_lt.mp (lt_of_not_ge outside)
    have pos : 0<1/2+t/(2*δ) := by have h:= (lt_div_iff₀ (by positivity:0<2*δ)).mpr (show -(1/2 : ℝ)*(2*δ)<t by linarith only [near.1]);linarith
    have small : 1/2+t/(2*δ)<1 := by have h:= (div_lt_iff₀ (by positivity:0<2*δ)).mpr (show t<(1/2 : ℝ)*(2*δ) by linarith only [near.2]);linarith
    rw [clippedHalfTurn,max_eq_right pos.le,min_eq_right small.le,
      AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0) (show 1/2+t/(2*δ)∈Ico (0:ℝ) (0+1) from ⟨pos.le,by simpa using small⟩) (by norm_num : (1/2:ℝ)∈Ico 0 (0+1))]
    constructor
    · intro h
      have zero:t/(2*δ)=0 := by linarith
      exact (div_eq_zero_iff.mp zero).resolve_right (by positivity)
    · rintro rfl; simp

/-- A compact normal collar yields a circle-valued transverse coordinate on
the entire physical ball. Its midpoint fiber is precisely the original
material surface, also outside the chosen collar. -/
theorem a_proper_oriented_embedded_material_sheet_has_a_circle_phase_on_a_ball
    {M:Type*}[TopologicalSpace M] (X N : M→E3)(cX:Continuous X)(cN:Continuous N)
    (proper:IsProperMap X)(unit:∀p,‖N p‖=1)
    (x:E3)(R:ℝ)
    {U:Set M}{r:ℝ}{signed:E3→ℝ}
    (core: X ⁻¹' closedBall x (R+2) ⊆ U)(rp:0<r)
    (tube:IsOpenEmbedding ((U ×ˢ ball (0:ℝ) r).domRestrict (fun v:M×ℝ=>X v.1+v.2 • N v.1)))
    (cs:ContinuousOn signed (range ((U ×ˢ ball (0:ℝ) r).domRestrict (fun v:M×ℝ=>X v.1+v.2 • N v.1))))
    (coord:∀q:U ×ˢ ball (0:ℝ) r, signed (X q.1.1+q.1.2 • N q.1.1)=q.1.2) :
    ∃ δ>0,∃ phase:E3→AddCircle (1:ℝ),
      ContinuousOn phase (ball x R) ∧
      (∀y∈ball x R, phase y=((1/2:ℝ):AddCircle (1:ℝ)) ↔ y∈range X) ∧
      ∀p:M,X p∈ball x R → signed (X p)=0 ∧
        ∀ᶠ y in 𝓝 (X p), phase y = ((1/2+signed y/(2*δ):ℝ):AddCircle (1:ℝ)) := by
  classical
  let T:=fun v:M×ℝ=>X v.1+v.2 • N v.1
  let J: (U ×ˢ ball (0:ℝ) r)→E3 := (U ×ˢ ball (0:ℝ) r).domRestrict T
  let W:=range J
  let K:=X ⁻¹' closedBall x (R+2)
  let δ:=min (r/2) 1
  have dp:0<δ:=lt_min (by positivity) zero_lt_one
  have dr:δ<r:=(min_le_left _ _).trans_lt (by linarith)
  have d1:δ≤1:=min_le_right _ _
  have op:IsOpen W:=tube.isOpen_range
  let D:=T '' (K ×ˢ Icc (-δ) δ)
  have ct:Continuous T := (cX.comp continuous_fst).add (continuous_snd.smul (cN.comp continuous_fst))
  have closed:IsClosed D:=((proper.isCompact_preimage (isCompact_closedBall x (R+2))).prod isCompact_Icc |>.image ct).isClosed
  have inside:D⊆W:=by
    rintro y ⟨⟨p,t⟩,⟨hq,ht⟩,rfl⟩
    exact ⟨⟨(p,t),core hq,mem_ball.mpr (by rw [Real.dist_eq,sub_zero];exact (abs_le.mpr ht).trans_lt dr)⟩,rfl⟩
  have zero (p:M) (hx:X p∈ball x R) : X p∈W ∧ signed (X p)=0 := by
    have hq:X p∈closedBall x (R+2):=mem_closedBall.mpr (by linarith only [mem_ball.mp hx])
    let q:U ×ˢ ball (0:ℝ) r := ⟨(p,0),core hq,mem_ball_self rp⟩
    have val:J q=X p:=by change X p+(0:ℝ)•N p=X p;simp
    exact ⟨⟨q,val⟩,by simpa only [q,zero_smul,add_zero] using coord q⟩
  let phase:=fun y:E3=>if y∈W then ((clippedHalfTurn δ (signed y):ℝ):AddCircle (1:ℝ)) else 0
  have cPc:Continuous (fun t:ℝ=>((clippedHalfTurn δ t:ℝ):AddCircle (1:ℝ))) :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).continuous.comp (continuous_const.min (continuous_const.max (continuous_const.add (continuous_id.div_const _))))
  have onTube (y:E3)(hy:y∈W):phase y=((clippedHalfTurn δ (signed y):ℝ):AddCircle (1:ℝ)):=by simp [phase,hy]
  have non (y:E3)(yb:y∈ball x R)(hd:y∉D):phase y=0:=by
    by_cases hw:y∈W
    · obtain ⟨q,hq⟩:=hw
      rw [onTube y ⟨q,hq⟩,← hq]
      have v:signed (J q)=q.1.2:=coord q
      rw [v]; apply clippedHalfTurn_outside dp
      by_contra! short
      have diff:dist (X q.1.1) y=|q.1.2|:=by
        rw [←hq];change dist (X q.1.1) (X q.1.1+q.1.2 • N q.1.1)=_
        rw [dist_eq_norm];simp only [sub_add_cancel_left,norm_neg,norm_smul,unit,mul_one,Real.norm_eq_abs]
      have base: X q.1.1 ∈ closedBall x (R+2) := mem_closedBall.mpr (by linarith only [dist_triangle (X q.1.1) y x,diff,short,mem_ball.mp yb,d1])
      exact hd ⟨q.1,⟨base,abs_le.mp short.le⟩,hq⟩
    · simp [phase,hw]
  refine ⟨δ,dp,phase,?_,?_,?_⟩
  · intro y yb
    by_cases hw:y∈W
    · exact ((cPc.continuousAt.comp (cs.continuousAt (op.mem_nhds hw))).congr_of_eventuallyEq
        (Filter.mem_of_superset (op.mem_nhds hw) (fun t ht=>onTube t ht))).continuousWithinAt
    · have hd:y∉D:=fun h=>hw (inside h)
      exact (continuousAt_const.congr_of_eventuallyEq (Filter.mem_of_superset
        ((isOpen_ball.inter closed.isOpen_compl).mem_nhds ⟨yb,hd⟩) (fun v hv=>non v hv.1 hv.2))).continuousWithinAt
  · intro y hy
    constructor
    · intro mid
      by_cases hw:y∈W
      · obtain ⟨q,hq⟩:=hw
        rw [onTube y ⟨q,hq⟩,←hq,show signed (J q)=q.1.2 from coord q] at mid
        have eq: q.1.2=0:=(clippedHalfTurn_midpoint dp).mp mid
        refine ⟨q.1.1,?_⟩;rw [←hq];change _=X q.1.1+q.1.2 • N q.1.1;rw [eq,zero_smul,add_zero]
      · have h0:phase y=0:=by simp [phase,hw]
        have h1:= (clippedHalfTurn_midpoint dp (t:=δ)).mp (by rw [clippedHalfTurn_outside dp (le_abs_self δ),←h0];exact mid)
        exact (dp.ne' h1).elim
    · rintro ⟨p,rfl⟩;rw [onTube _ (zero p hy).1];exact (clippedHalfTurn_midpoint dp).mpr (zero p hy).2
  · intro p hp
    obtain ⟨hw,hz⟩:=zero p hp
    refine ⟨hz,?_⟩
    have ca:=cs.continuousAt (op.mem_nhds hw)
    have nb:∀ᶠ y in 𝓝 (X p),signed y∈Ioo (-δ) δ:=ca (isOpen_Ioo.mem_nhds (by rw [hz];constructor <;> linarith))
    filter_upwards [op.mem_nhds hw,nb] with y hy bounds
    rw [onTube y hy,clippedHalfTurn,max_eq_right,min_eq_right]
    · have h: signed y/(2*δ)≤1/2:=(div_le_iff₀ (by positivity)).mpr (by linarith only [bounds.2]);linarith
    · have h: -(1/2)≤signed y/(2*δ):=(le_div_iff₀ (by positivity)).mpr (by linarith only [bounds.1]);linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_oriented_embedded_material_sheet_has_a_circle_phase_on_a_ball

