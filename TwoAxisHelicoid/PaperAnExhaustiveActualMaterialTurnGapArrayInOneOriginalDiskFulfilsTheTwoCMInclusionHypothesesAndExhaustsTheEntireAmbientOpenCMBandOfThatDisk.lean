import TwoAxisHelicoid.PaperTheSignedCartesianCoordinatesCenteredAtATrueColumnIdentifyItsRadianRaysWithTheCMPhysicalBandMapAndPreserveAllAmbientDistances
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem an_exhaustive_turn_gap_array_of_actual_polar_graphs_in_one_captured_disk_gives_the_ordered_colding_minicozzi_sheets_and_exactly_covers_all_material_in_the_ambient_open_band
    {M:Type*}[TopologicalSpace M](X:M→E3)(cont:Continuous X){m z:E3}(unit:‖m‖=1)
    {e:ℝ}(sg:e=1 ∨ e= -1){lo hi B:ℝ}(lp:0<lo)(lh:lo<hi)(Bp:0<B){j:ℕ}{b η:ℝ}
    (size:hi+η≤b){V:Set M}(inside:∀q:M,dist (X q) z<b → q∈V):
    let c:=inner ℝ z m
    let P:=concentrationPlaneProjection unit
    let J:=concentrationPlaneInclusion unit
    let H:=fun q:M=>inner ℝ (X q) m
    let y:=fun x:ℝ×ℝ=>P z+x.1 • orientationRay (x.2:OrientationCircle)
    let K:=Icc lo hi ×ˢ Icc 0 B
    let D:=Icc lo hi ×ˢ Icc 0 (B+1)
    let Y:=fun q:M=>signedTrueColumnCartesianFrame unit e (X q-z)
    ∀(G:ℝ×ℝ→M)(g:Fin j→C(K,M)),(Continuous (fun x:D=>G x.val)) →
      (∀x∈D,P (X (G x))=y x ∧ |H (G x)-c|<η) →
      (∀i k,P (X (g i k))=y k.val) →
      (∀k:K,let u:=H (G k.val)
        let v:=H (G (k.val.1,k.val.2+1))
        ((e=1 ∧ u<v) ∨ (e= -1 ∧ v<u)) ∧ StrictMono (fun t=>H (g t k)) ∧
        range (fun t=>H (g t k))={h:ℝ|h∈Ioo (min u v) (max u v) ∧ J (y k.val)+h • m∈range X}) →
      ∃(u:ℝ×ℝ→ℝ)(v:Fin j→ℝ×ℝ→ℝ),OtherHalfOrderedSheets lo hi 0 (2*Real.pi*B) u v ∧
        (∀x∈Icc lo hi ×ˢ Icc 0 (2*Real.pi*B+2*Real.pi),|u x|<η ∧ ∃q∈V,Y q=otherHalfBandMap (x.1,x.2,u x)) ∧
        (∀i:Fin j,∀x∈otherHalfBandStrip lo hi 0 (2*Real.pi*B),∃q∈V,Y q=otherHalfBandMap (x.1,x.2,v i x)) ∧
        ∀q:M,Y q∈otherHalfBandSpace lo hi 0 (2*Real.pi*B) u →
          ∃i:Fin j,∃x∈otherHalfBandStrip lo hi 0 (2*Real.pi*B),Y q=otherHalfBandMap (x.1,x.2,v i x):=by
  classical
  intro c P J H y K D Y G g cg main proj data
  let HH:=fun x:ℝ×ℝ=>H (G x)
  let α:=fun x:ℝ×ℝ=>(x.1,x.2/(2*Real.pi))
  have ch:Continuous H:=cont.inner continuous_const
  let gg:=fun i:Fin j=>(⟨fun k=>H (g i k),ch.comp (g i).continuous⟩:C(K,ℝ))
  have hh:ContinuousOn HH D:=continuousOn_iff_continuous_domRestrict.mpr (ch.comp cg)
  have mid(k:K)(i:Fin j):H (g i k)∈Ioo (min (HH k.val) (HH (k.val.1,k.val.2+1))) (max (HH k.val) (HH (k.val.1,k.val.2+1))):=by
    have mem:H (g i k)∈range (fun t=>H (g t k)):=mem_range_self i
    rw [(data k).2.2] at mem
    exact mem.1
  obtain ⟨u,v,sheets,uc,vc⟩:=an_entire_turn_gap_of_ordered_true_polar_heights_gives_the_exact_colding_minicozzi_ordered_sheets_with_decreasing_radian_turn_separation_and_the_same_number_of_material_sheets lp lh Bp sg c HH hh gg (fun k=>⟨(data k).1,(data k).2.1,mid k⟩)
  obtain ⟨decomp,_,frame,bound⟩:=the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit sg
  have tp:=Real.two_pi_pos
  have dom(x:ℝ×ℝ)(hx:x∈Icc lo hi ×ˢ Icc 0 (2*Real.pi*B+2*Real.pi)):α x∈D:=⟨hx.1,div_nonneg hx.2.1 tp.le,(div_le_iff₀ tp).mpr (by linarith only [hx.2.2])⟩
  have full(k:K):k.val∈D:=⟨k.property.1,k.property.2.1,by linarith only [k.property.2.2]⟩
  have next(k:K):(k.val.1,k.val.2+1)∈D:=⟨k.property.1,by linarith only [k.property.2.1],by linarith only [k.property.2.2]⟩
  have mp(k:K)(t:Fin j):|H (g t k)-c|<η:=by
    have a:=abs_lt.mp (main _ (full k)).2
    have b':=abs_lt.mp (main _ (next k)).2
    have l:=mid k t
    rw [mem_Ioo] at l
    change min (H (G k.val)) (H (G (k.val.1,k.val.2+1))) < H (g t k) ∧ H (g t k) < max (H (G k.val)) (H (G (k.val.1,k.val.2+1))) at l
    rcases min_lt_iff.mp l.1 with h|h <;> rcases lt_max_iff.mp l.2 with f|f <;> apply abs_lt.mpr <;> constructor <;> linarith only [a.1,a.2,b'.1,b'.2,h,f]
  have within(q:M)(x:ℝ×ℝ)(hx:x.1∈Icc lo hi)(eq:P (X q)=y x)(lim:|H q-c|<η):q∈V:=by
    apply inside
    have le:=bound (X q) z x.1 x.2 (lp.le.trans hx.1) eq
    change dist (X q) z≤x.1+|H q-c| at le
    linarith only [le,lim,hx.2,size]
  have plus(r θ:ℝ):α (r,θ+2*Real.pi)=(r,θ/(2*Real.pi)+1):=by change (r,(θ+2*Real.pi)/(2*Real.pi))=_;rw [add_div,div_self tp.ne']
  refine ⟨u,v,sheets,?_,?_,?_⟩
  · intro x hx
    have h:=main _ (dom x hx)
    rw [uc]
    constructor
    · change |-e*(H (G (α x))-c)| < η
      rw [abs_mul,abs_neg,show |e|=1 by rcases sg with eq|eq <;> simp [eq],one_mul];exact h.2
    · exact ⟨_,within _ (α x) hx.1 h.1 h.2,frame _ _ _ _ h.1⟩
  · intro i x hx
    obtain ⟨k,hk,rep⟩:=vc i x hx
    let t:=if e=1 then i else i.rev
    have py:=proj t k
    have pr:P (X (g t k))=y (α x):=py.trans (congrArg y hk)
    refine ⟨_,within _ _ k.property.1 py (mp k t),?_⟩
    rw [rep];exact frame _ _ _ _ pr
  · rintro q ⟨⟨r,θ,h⟩,mem,eq⟩
    obtain ⟨hr,hθ,hbelow,habove⟩:=mem
    have ns:(r,θ)∈otherHalfBandStrip lo hi 0 (2*Real.pi*B):=⟨hr,hθ⟩
    let k:K:=⟨α (r,θ),⟨hr.1.le,hr.2.le⟩,div_nonneg hθ.1.le tp.le,(div_le_iff₀ tp).mpr (by linarith only [hθ.2])⟩
    have start:=main _ (full k)
    have compare:=frame _ _ r θ start.1
    change Y (G k.val)=otherHalfBandMap (r,θ,-e*(H (G k.val)-c)) at compare
    have pe:P (X q)=y k.val:=by
      rw [←start.1]
      have p0:=congrFun eq 0
      have p1:=congrFun eq 1
      have g0:=congrFun compare 0
      have g1:=congrFun compare 1
      change r*Real.cos θ=(P (X q-z)).re at p0
      change r*Real.sin θ=(P (X q-z)).im at p1
      change (P (X (G k.val)-z)).re=r*Real.cos θ at g0
      change (P (X (G k.val)-z)).im=r*Real.sin θ at g1
      have pr:P (X q-z)=P (X (G k.val)-z):=Complex.ext (p0.symm.trans g0.symm) (p1.symm.trans g1.symm)
      rw [P.map_sub,P.map_sub] at pr
      exact sub_left_inj.mp pr
    have he:=congrFun eq 2
    change h= -e*inner ℝ (X q-z) m at he
    rw [inner_sub_left] at he
    change h= -e*(H q-c) at he
    rw [uc] at hbelow
    change -e*(HH (α (r,θ+2*Real.pi))-c)<h at hbelow
    rw [plus] at hbelow
    rw [uc] at habove
    change -e*(HH (k.val.1,k.val.2+1)-c)<h at hbelow
    change h< -e*(HH k.val-c) at habove
    have lim:H q∈Ioo (min (HH k.val) (HH (k.val.1,k.val.2+1))) (max (HH k.val) (HH (k.val.1,k.val.2+1))):=by
      rcases (data k).1 with ⟨se,up⟩|⟨se,down⟩
      · rw [min_eq_left up.le,max_eq_right up.le]
        rw [se] at he hbelow habove
        constructor <;> linarith only [he,hbelow,habove]
      · rw [min_eq_right down.le,max_eq_left down.le]
        rw [se] at he hbelow habove
        constructor <;> linarith only [he,hbelow,habove]
    have ht:J (y k.val)+H q • m∈range X:=⟨q,by rw [←pe];exact (decomp (X q)).symm⟩
    have val:H q∈range (fun i=>H (g i k)):=by rw [(data k).2.2];exact ⟨lim,ht⟩
    obtain ⟨t,et⟩:=val
    let i:=if e=1 then t else t.rev
    have index:(if e=1 then i else i.rev)=t:=by by_cases se:e=1 <;> simp [i,se]
    obtain ⟨k',hk',value⟩:=vc i _ ns
    have kk:k'=k:=Subtype.ext hk'
    rw [kk,index] at value
    refine ⟨i,(r,θ),ns,?_⟩
    change Y q=otherHalfBandMap (r,θ,v i (r,θ))
    rw [value]
    change Y q=otherHalfBandMap (r,θ,-e*(H (g t k)-c))
    change H (g t k)=H q at et
    rw [et]
    exact frame _ _ _ _ pe
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_exhaustive_turn_gap_array_of_actual_polar_graphs_in_one_captured_disk_gives_the_ordered_colding_minicozzi_sheets_and_exactly_covers_all_material_in_the_ambient_open_band
