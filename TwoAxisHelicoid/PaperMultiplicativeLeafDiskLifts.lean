import TwoAxisHelicoid.PaperCompactFamilyLowLifts
import TwoAxisHelicoid.PaperTransverseLeafProjection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- A compact family of nonvanishing planar paths starting at one lifts
jointly continuously on a sufficiently low transverse sheet after multiplication
by the initial projected point. The threshold is relative to the starting
radius; it is independent of the point and of the leaf realizing the
stated uniform radii. -/
theorem compact_nonzero_paths_lift_on_scaled_low_sheets
    {K M:Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace M] [T2Space M]
    (B:C(unitInterval,C(K,ℂ))) {ρ δ d b:ℝ} (rp:0<ρ)(dp:0<δ)(lp:0<d)(bp:0<b)
    (start:∀k,B 0 k=1) (lower:∀t k,b≤‖B t k‖) :
    ∃C η:ℝ,1≤C ∧ 0<η ∧ ∀(P:M→ℂ)(h r:M→ℝ),
      Continuous h → Continuous r → (∀q,0<h q) → (∀q,‖P q‖≤r q) →
      IsLocalHomeomorphOn P {q|h q<d*r q} →
      (∀y,h y<δ*r y → ∃ f:ball (P y) (ρ*r y)→M,Continuous f ∧
        (∀z:ball (P y) (ρ*r y),(z:ℂ)=P y→f z=y) ∧
        ∀z:ball (P y) (ρ*r y),P (f z)=z ∧ h (f z)≤8*h y) →
      ∀y:M,P y≠0→h y<η*‖P y‖ →
        ∃F:C(unitInterval×K,M),(∀k,F (0,k)=y) ∧
          (∀t k,P (F (t,k))=B t k*P y ∧ h (F (t,k))≤C*h y) ∧
          ∀k,(∀t,B t k=1)→∀t,F (t,k)=y:=by
  obtain ⟨C,c1,lifts⟩:=compact_family_uniform_low_lift_bound (M:=M) B (mul_pos rp bp)
  have cp:0<C:=zero_lt_one.trans_le c1
  let D:=min δ d*b
  have Dp:0<D:=mul_pos (lt_min dp lp) bp
  refine ⟨C,D/C,c1,div_pos Dp cp,?_⟩
  intro P h r ch cr positive norm loc sections y yn low
  let p:=P y
  have pn:0<‖p‖:=norm_pos_iff.mpr yn
  let P'(v:M):=P v/p
  let h'(v:M):=h v/‖p‖
  have startLow:C*h' y<D:=by
    apply (lt_div_iff₀' cp).mp
    exact (div_lt_iff₀ pn).mpr low
  have rad(v:M)(t:unitInterval)(k:K)(hit:P' v=B t k):b*‖p‖≤r v:=by
    have eq:P v=B t k*p:=(div_eq_iff yn).mp hit
    exact (mul_le_mul_of_nonneg_right (lower t k) pn.le).trans
      (by simpa [eq,norm_mul] using norm v)
  have sec (k:K)(t:unitInterval)(v:M)(hit:P' v=B t k)(small:h' v<D):
      ∃f:ball (P' v) (ρ*b)→M,Continuous f ∧ (∀z:ball (P' v) (ρ*b),(z:ℂ)=P' v→f z=v) ∧
        ∀z:ball (P' v) (ρ*b),P' (f z)=z ∧ h' (f z)≤8*h' v:=by
    have sr:b*‖p‖≤r v:=rad v t k hit
    have hh:h v<δ*r v:=by
      have small':h v<D*‖p‖:=(div_lt_iff₀ pn).mp small
      apply small'.trans_le
      dsimp [D];rw [mul_assoc]
      exact mul_le_mul (min_le_left _ _) sr (mul_nonneg bp.le pn.le) dp.le
    obtain ⟨f,cf,at0,cover⟩:=sections v hh
    let map:ball (P' v) (ρ*b)→ball (P v) (ρ*r v):=fun z=>⟨(z:ℂ)*p,by
      have eq:P v=P' v*p:=(div_mul_cancel₀ _ yn).symm
      rw [mem_ball,eq,dist_eq_norm,←sub_mul,norm_mul]
      have lt:=mul_lt_mul_of_pos_right (mem_ball.mp z.property) pn
      rw [dist_eq_norm] at lt
      apply lt.trans_le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left sr rp.le⟩
    have cm:Continuous map:=(continuous_subtype_val.mul continuous_const).subtype_mk _
    refine ⟨f ∘ map,cf.comp cm,?_,?_⟩
    · intro z eq
      apply at0
      change (z:ℂ)*p=P v
      rw [eq];exact div_mul_cancel₀ _ yn
    · intro z
      obtain ⟨eq,bd⟩:=cover (map z)
      constructor
      · change P (f (map z))/p=z
        change P (f (map z))=(z:ℂ)*p at eq
        rw [eq,mul_div_cancel_right₀ _ yn]
      · change h (f (map z))/‖p‖≤8*(h v/‖p‖)
        rw [←mul_div_assoc];exact div_le_div_of_nonneg_right bd pn.le
  have lift(k:K):∃g:C(unitInterval,M),g 0=y ∧ ∀t,P' (g t)=B t k ∧ h' (g t)≤C*h' y:=by
    obtain ⟨g,g0,good⟩:=lifts k univ P' h' D (fun v _=>div_pos (positive v) pn)
      (fun t v _ hit small=>by
        obtain ⟨f,cf,at0,gr⟩:=sec k t v hit small
        exact ⟨f,cf,at0,fun z=>⟨mem_univ _,gr z⟩⟩)
      y (mem_univ _) (by rw [start];exact div_self yn) startLow
    exact ⟨g,g0,fun t=>(good t).2⟩
  choose γ at0 fits using lift
  let U:={v:M|h v<d*r v}
  have op:IsOpen U:=isOpen_lt ch (continuous_const.mul cr)
  have inside(t:unitInterval)(k:K):γ k t∈U:=by
    have small':h (γ k t)<D*‖p‖:=(div_lt_iff₀ pn).mp (((fits k t).2).trans_lt startLow)
    apply small'.trans_le
    dsimp [D];rw [mul_assoc]
    exact mul_le_mul (min_le_right _ _) (rad _ _ _ (fits k t).1) (mul_nonneg bp.le pn.le) lp.le
  let G:unitInterval×K→U:=fun z=>⟨γ z.2 z.1,inside _ _⟩
  let base:C(unitInterval×K,ℂ):=⟨fun z=>B z.1 z.2*p,by fun_prop⟩
  have lifted:(fun v:U=>P v) ∘ G=base:=funext fun z=>(div_eq_iff yn).mp (fits _ _).1
  have cG:Continuous G:=(local_homeomorph_on_open_domain op loc).continuous_lift
    (T2Space.isSeparatedMap _) base lifted
    (continuous_induced_rng.mpr (by
      change Continuous (fun k=>γ k 0)
      simpa only [at0] using (continuous_const:Continuous (fun _:K=>y))))
    (fun k=>(γ k).continuous.subtype_mk _)
  refine ⟨⟨fun z=>γ z.2 z.1,continuous_subtype_val.comp cG⟩,at0,?_,?_⟩
  · intro t k
    refine ⟨(div_eq_iff yn).mp (fits _ _).1,?_⟩
    have bound:= (fits k t).2
    change h (γ k t)/‖p‖≤C*(h y/‖p‖) at bound
    rw [←mul_div_assoc] at bound
    exact (div_le_div_iff_of_pos_right pn).mp bound
  · intro k flat t
    let startPt:U:=G (0,k)
    have same:(fun s:unitInterval=>G (s,k))=fun _=>startPt:=
      (T2Space.isSeparatedMap (fun v:U=>P v)).eq_of_comp_eq
        (local_homeomorph_on_open_domain op loc).isLocallyInjective
        ((γ k).continuous.subtype_mk _) continuous_const (by
          ext s
          change P (γ k s)=P (γ k 0)
          rw [at0,(div_eq_iff yn).mp (fits k s).1,flat,one_mul]) 0 rfl
    exact (congrArg Subtype.val (congrFun same t)).trans (at0 k)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_nonzero_paths_lift_on_scaled_low_sheets
