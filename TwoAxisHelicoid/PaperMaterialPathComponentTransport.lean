import TwoAxisHelicoid.PaperInfiniteSheetPathTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval
/-- A physical continuation curve in the image of the embedding lifts to
a connected piece of the actual inverse image of the physical ball. -/
theorem material_path_stays_in_component {Y:Type*} [TopologicalSpace Y]
    {Z:Y→E3} (emb:IsEmbedding Z) {path:unitInterval→E3} (co:Continuous path)
    (live:∀t,path t∈range Z) {p:Y} (base:Z p=path 0)
    {x:E3} {r:ℝ} (fit:∀t,dist (path t) x<r) (t:unitInterval):
    ∃q∈connectedComponentIn (Z ⁻¹' ball x r) p,Z q=path t:=by
  let e:=emb.toHomeomorph
  let γ:unitInterval→Y:=fun s=>e.symm ⟨path s,live s⟩
  have cg:Continuous γ:=e.symm.continuous.comp (co.subtype_mk live)
  have eq(s:unitInterval):Z (γ s)=path s:=congrArg Subtype.val (e.apply_symm_apply ⟨path s,live s⟩)
  have first:γ 0=p:=emb.injective ((eq 0).trans base.symm)
  have sub:range γ⊆Z ⁻¹' ball x r:=by
    rintro _ ⟨v,rfl⟩
    exact mem_ball.mpr ((eq v).symm ▸ fit v)
  have member:p∈range γ:=⟨0,first⟩
  exact ⟨γ t,(isPreconnected_range cg).subset_connectedComponentIn member sub (mem_range_self t),eq t⟩

/-- Transfer real material labels from all sufficiently close initial sheets
to the end of a short path. Boundedness of the normal, existence of
unlabelled lifts and order are independent geometric inputs. -/
theorem marked_normal_heights_survive_short_path {ι Y:Type*} [TopologicalSpace Y]
    {l:Filter ι} {Z:ι→Y→E3} (emb:∀i,IsEmbedding (Z i))
    (X V:unitInterval→E3) (xc:Continuous X) (vc:Continuous V) (unit:∀t,‖V t‖=1)
    {x:E3} {r:ℝ} (rp:0<r) (near:∀t,dist (X t) x<r/2)
    (T W:Set Y)
    (label:∀ᶠ i in l,∀p∈T,dist (Z i p) x<r→connectedComponentIn ((Z i) ⁻¹' ball x (2*r)) p⊆W)
    (lift:∀ε>0,∃δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀b:ℝ,|b|<δ→X 0+b • V 0∈range (Z i) →
        ∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ X t+g t • V t∈range (Z i))
    (ord:∃d:ℝ,0<d ∧ ∀ᶠ i in l,∀u v:C(unitInterval,ℝ),
      (∀t,|u t|<d ∧ |v t|<d) → (∀t,X t+u t • V t∈range (Z i)) →
      (∀t,X t+v t • V t∈range (Z i)) → u 0<v 0→∀t,u t<v t)
    (initial:UnboundedHeightMultiplicity l (fun i b=>∃p∈T,Z i p=X 0+b • V 0)):
    ∀t,UnboundedHeightMultiplicity l (fun i b=>∃p∈W,Z i p=X t+b • V t):=by
  classical
  obtain ⟨d,dp,order⟩:=ord
  intro t ε ep k
  let h:=min (r/2) (min d ε)
  have hp:0<h:=lt_min (half_pos rp) (lt_min dp ep)
  obtain ⟨δ,δp,go⟩:=lift h hp
  filter_upwards [label,order,go,initial δ δp k] with i mark ordered cont many
  obtain ⟨S,sk,starts⟩:=many
  let e:=S.orderIsoOfFin sk
  have take(q:Fin k):∃(p:Y)(g:C(unitInterval,ℝ)),p∈T ∧ Z i p=X 0+(e q:ℝ) • V 0 ∧
       g 0=e q ∧ ∀s,|g s|<h ∧ X s+g s • V s∈range (Z i):=by
    obtain ⟨small,p,pt,pb⟩:=starts (e q) (e q).property
    obtain ⟨g,at0,inAll⟩:=cont _ small ⟨p,pb⟩
    exact ⟨p,g,pt,pb,at0,inAll⟩
  choose P G color center at0 ok using take
  have fit(q:Fin k)(s:unitInterval):dist (X s+G q s • V s) x<r:=by
    have dd:dist (X s+G q s • V s) (X s)=|G q s|:=by
      simp [dist_eq_norm,norm_smul,unit,Real.norm_eq_abs]
    linarith only [dist_triangle (X s+G q s • V s) (X s) x,dd,near s, (ok q s).1,min_le_left (r/2) (min d ε)]
  have heads(q:Fin k):Z i (P q)=X 0+G q 0 • V 0:=by rw [at0,center]
  have endp(q:Fin k):∃p∈W,Z i p=X t+(G q t) • V t:=by
    obtain ⟨p,cp,here⟩:=material_path_stays_in_component (emb i) (xc.add ((G q).continuous.smul vc))
      (fun s=>(ok q s).2) (heads q) (x:=x) (r:=2*r) (fun s=>(fit q s).trans (by linarith)) t
    exact ⟨p,mark (P q) (color q) (heads q ▸ fit q 0) cp,here⟩
  have inc:StrictMono (fun q:Fin k=>G q t):=by
    intro v w hlt
    apply ordered (G v) (G w) (fun s=>⟨(ok v s).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (ok w s).1.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
      (fun s=>(ok v s).2) (fun s=>(ok w s).2) _ t
    rw [at0,at0]
    exact e.strictMono hlt
  refine ⟨Finset.univ.image (fun q:Fin k=>G q t),?_,?_⟩
  · rw [Finset.card_image_of_injective _ inc.injective,Finset.card_univ,Fintype.card_fin]
  · intro v hv
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hv
    exact ⟨(ok q t).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),endp q⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_normal_heights_survive_short_path
