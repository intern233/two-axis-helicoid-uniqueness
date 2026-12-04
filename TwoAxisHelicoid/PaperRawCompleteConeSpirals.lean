import TwoAxisHelicoid.PaperExactNormalProjectionCoordinate
import TwoAxisHelicoid.PaperRawConeAngularCharts
import TwoAxisHelicoid.PaperRawConeMeetsPositiveLeaf
import TwoAxisHelicoid.PaperCompleteAngularLogArcs
import TwoAxisHelicoid.PaperCompleteConeSpiralEscape
import TwoAxisHelicoid.PaperCutLeafLogarithm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology Manifold RealInnerProductSpace

/-- Through every point of every sufficiently low circular cone the raw
one-sided leaf carries an embedded complete angular spiral. Its two
ends run in opposite radial directions. -/
theorem raw_original_axis_all_low_cone_points_on_complete_spirals
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    : ∃P:E3→L[ℝ]ℂ,(∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      (∀z:ℂ,P ((normalReferencePlaneCoordinates flat.1 z):E3)=z) ∧
      ∃θ:ℝ,0<θ ∧ ∀d:ℝ,0<d→d<θ→ (∃y∈A.leaf m,inner ℝ y m=d*‖P y‖) ∧
      ∀y∈A.leaf m,inner ℝ y m=d*‖P y‖→
        ∃(Y:C(ℝ,E3))(g:C(ℝ,ℝ)),Y 0=y ∧ g 0=0 ∧ Topology.IsEmbedding Y ∧
          (∀t:ℝ,Y t∈A.leaf m ∧ inner ℝ (Y t) m=d*‖P (Y t)‖ ∧
            P (Y t)=Complex.exp (⟨g t,t⟩:ℂ)*P y) ∧
          ((Tendsto g atTop atTop ∧ Tendsto g atBot atBot) ∨
            (Tendsto g atTop atBot ∧ Tendsto g atBot atTop)):=by
  obtain ⟨P,np,split,ker,coords⟩:=complex_projection_normal_plane_coordinate_estimates m flat.1
  obtain ⟨θ,θp,arcs⟩:=raw_original_axis_low_cones_have_uniform_angular_arcs s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker zero_lt_one
  obtain ⟨_,_,side,_,_,_,_,closed,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨X,emb,rangeX,_,xcut⟩:=raw_normal_original_axis_global_plane_coordinates s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat
  rw [raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat] at rangeX
  obtain ⟨Log,clog,elog⟩:=cut_leaf_projection_has_complex_logarithm X emb m xcut P P.continuous ker
  rw [rangeX] at clog elog
  have pm:P m=0:=(ker m).mpr ⟨1,one_smul _ _⟩
  refine ⟨P,np,split,ker,coords,θ,θp,?_⟩
  intro d dp dt
  obtain ⟨w,wl,cw,_⟩:=raw_original_axis_every_positive_cone_meets_leaf s horizontal vertical finer shrinks A iso
    blowup regular hits outside N nc unit orth m axis flat P pm split dp
  refine ⟨⟨w,wl,cw⟩,?_⟩
  intro y yl cy
  let M:={v:E3|v∈A.leaf m ∧ inner ℝ v m=d*‖P v‖}
  let J:=Icc (-(1/4):ℝ) (1/4)
  have step(v:M):∃f:C(J,ℝ×M),f ⟨0,by constructor <;> norm_num⟩=(0,v) ∧
       ∀t:J,P ((f t).2:E3)=Complex.exp (⟨(f t).1,(t:ℝ)⟩:ℂ)*P (v:E3):=by
    obtain ⟨g,V,g0,V0,pr,_⟩:=arcs d dp dt v v.2.1 v.2.2
    let Z:C(J,M):=⟨fun t=>⟨V t,(pr t).1,(pr t).2.2⟩,V.continuous.subtype_mk _⟩
    refine ⟨⟨fun t=>(g t,Z t),g.continuous.prodMk Z.continuous⟩,Prod.ext g0 (Subtype.ext V0),?_⟩
    intro t
    exact (pr t).2.1
  obtain ⟨F,F0,pr⟩:=continue_full_angular_log_arcs (fun v:M=>P (v:E3)) step ⟨y,yl,cy⟩
  let Y:C(ℝ,E3):=⟨fun t=>(F t).2.1,continuous_subtype_val.comp (continuous_snd.comp F.continuous)⟩
  let g:C(ℝ,ℝ):=⟨fun t=>(F t).1,continuous_fst.comp F.continuous⟩
  have Y0:Y 0=y:=congrArg (fun v:ℝ×M=>(v.2:E3)) F0
  have g0:g 0=0:=congrArg Prod.fst F0
  have mem(t:ℝ):Y t∈A.leaf m:=(F t).2.2.1
  have cone(t:ℝ):inner ℝ (Y t) m=d*‖P (Y t)‖:=(F t).2.2.2
  have pn:P y≠0:=by intro hn;have h:0 < inner ℝ y m:=(side y yl).1;rw [cy,hn,norm_zero,mul_zero] at h;exact lt_irrefl _ h
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have S(v:E3):‖v‖≤‖P v‖+|T v|:=by rw [act];exact split v
  obtain ⟨embY,_,ends⟩:=full_cone_angular_spiral_has_opposite_radial_ends (A.leaf m) P T S
    (fun v hv hp=>closed v hv ((act v) ▸ hp)) Log clog elog dp Y g g0 mem
    (fun t=>(act _).trans (cone t)) (Y0 ▸ pn) (fun t=>Y0 ▸ pr t)
  exact ⟨Y,g,Y0,g0,embY,fun t=>⟨mem t,cone t,pr t⟩,ends⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_all_low_cone_points_on_complete_spirals
