import TwoAxisHelicoid.PaperAProperFiniteCoverOverTheWholeSimplyConnectedParameterBaseHasFinitelyManyExhaustiveGlobalSheets
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- For the entire simply connected base, including all its parameter
edges, finitely many globally continuous actual surface sections give
every material point in the height band exactly once. -/
theorem all_points_enclosed_by_two_far_genuine_walls_are_exhausted_by_finitely_many_global_material_sections
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    let H:=fun p=>inner ℝ m (X p)
    ∃R>0,∀{I:Type*}[TopologicalSpace I][T2Space I][SimplyConnectedSpace I][LocallyPathConnectedSpace I],∀(_o:I)(b:C(I,E3))(lo hi:C(I,ℝ)),(∀i,inner ℝ m (b i)=0 ∧ R≤‖b i‖)→
      (∀i,lo i<hi i ∧ |lo i|≤‖b i‖ ∧ |hi i|≤‖b i‖)→(∀i,b i+lo i • m∈s.image ∧ b i+hi i • m∈s.image)→
      ∃n:ℕ,∃G:Fin n→C(I,s.carrier),(∀j i,Q (G j i)=b i ∧ H (G j i)∈Icc (lo i) (hi i)) ∧
        ∀i p,Q p=b i→H p∈Icc (lo i) (hi i)→∃!j,G j i=p:=by
  intro X Q H
  obtain ⟨R,rp,all⟩:=all_original_material_points_between_far_ordered_equatorial_walls_form_a_proper_finite_cover s N nc unit orth axis mu tilt
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  refine ⟨R,rp,?_⟩
  intro I _ _ _ _ o b lo hi be bounds hits
  let D:Set (I×ℝ):={w|w.2∈Icc (lo w.1) (hi w.1) ∧ b w.1+w.2 • m∈s.image}
  let π:D→I:=fun w=>w.1.1
  obtain ⟨_,cov,fin⟩:=all b lo hi be bounds hits
  change IsCoveringMap π at cov
  have finite:(π ⁻¹' {o}).Finite:=fin o
  obtain ⟨n,g,sec,uniq,exh⟩:=a_covering_with_one_finite_fiber_over_a_simply_connected_base_has_finitely_many_exhaustive_global_sections π cov o finite
  let pos:=fun w:I×ℝ=>b w.1+w.2 • m
  have cp:Continuous pos:=(b.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  let mat:D→s.carrier:=fun w=>emb.isEmbedding.toHomeomorph.symm ⟨pos w.1,w.2.2⟩
  have cont:Continuous mat:=emb.isEmbedding.toHomeomorph.symm.continuous.comp ((cp.comp continuous_subtype_val).subtype_mk _)
  have eq(w:D):X (mat w)=pos w.1:=congrArg Subtype.val (emb.isEmbedding.toHomeomorph.apply_symm_apply ⟨pos w.1,w.2.2⟩)
  have height(w:D):H (mat w)=w.1.2:=by
    change inner ℝ m (X (mat w))=_
    rw [eq]
    change inner ℝ m (b w.1.1+w.1.2 • m)=_
    rw [inner_add_right,(be _).1,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one]
  have resol(p):X p=Q p+H p • m:=by
    change X p=fixedNormalProjection m (X p)+inner ℝ m (X p) • m
    rw [fixedNormalProjection_apply,projectedTangentVelocity,real_inner_comm m (X p)]
    abel
  have proj(w:D):Q (mat w)=b w.1.1:=by
    have e:=resol (mat w)
    rw [height,eq] at e
    change b w.1.1+w.1.2 • m=Q (mat w)+w.1.2 • m at e
    exact (add_right_cancel e).symm
  let G:=fun j:Fin n=>(⟨mat ∘ g j,cont.comp (g j).continuous⟩:C(I,s.carrier))
  have top(j:Fin n)(i:I):(g j i).1.1=i:=sec j i
  refine ⟨n,G,?_,?_⟩
  · intro j i
    change Q (mat (g j i))=b i ∧ H (mat (g j i))∈Icc (lo i) (hi i)
    rw [proj,height,top]
    have hi0: (g j i).1.2∈Icc (lo (g j i).1.1) (hi (g j i).1.1):=(g j i).2.1
    exact ⟨rfl,by simpa only [top] using hi0⟩
  · intro i p qp hp
    have px:X p=b i+H p • m:=(resol p).trans (by rw [qp])
    let w:D:=⟨(i,H p),hp,px ▸ mem_range_self p⟩
    obtain ⟨j,jq⟩:=exh w
    change g j i=w at jq
    have mw:mat w=p:=emb.injective ((eq w).trans px.symm)
    refine ⟨j,?_,?_⟩
    · change mat (g j i)=p;rw [jq,mw]
    · intro l le
      apply uniq i
      apply Subtype.ext
      apply Prod.ext
      · exact (top l i).trans (top j i).symm
      · have he:H (mat (g l i))=H p:=congrArg H le
        rw [height] at he
        exact he.trans (congrArg (fun q:D=>q.1.2) jq).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_points_enclosed_by_two_far_genuine_walls_are_exhausted_by_finitely_many_global_material_sections

